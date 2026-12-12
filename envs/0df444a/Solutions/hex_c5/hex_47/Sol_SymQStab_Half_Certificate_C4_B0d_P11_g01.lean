-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P11_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:08:52.341829+00:00
-- url     : https://prove2.me/submissions/fcc23b19-6085-4f76-bc2c-0b246ae2aadd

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_196_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14736595 14736595) (.lf 15993522 16012587)) (.spT (.lf 14735910 14735910) (.lf 15993522 16012587))) (.lf 21179786 21179786)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14735247 14735247) (.lf 15993522 16011330)) (.spT (.lf 14734607 14734607) (.lf 15993522 16011330))) (.lf 21177881 21177881)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26334615 26334615) (.lf 28862315 28898256)) (.spT (.lf 26332246 26332246) (.lf 28862315 28898256))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14733988 14733988) (.lf 15993522 16010077)) (.spT (.lf 14733392 14733392) (.lf 15993522 16010077))) (.lf 21176103 21176103)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14732818 14732818) (.lf 15993522 16008820)) (.spT (.lf 14732266 14732266) (.lf 15993522 16008820))) (.lf 21174452 21174452)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26330035 26330035) (.lf 28848229 28886680)) (.spT (.lf 26327983 26327983) (.lf 28848229 28886680))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14731736 14731736) (.lf 15993522 16008820)) (.spT (.lf 14731228 14731228) (.lf 15993522 16008820))) (.lf 21172929 21172929)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14730742 14730742) (.lf 15993522 16008820)) (.spT (.lf 14730278 14730278) (.lf 15993522 16008820))) (.lf 21171533 21171533)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26326089 26326089) (.lf 28848229 28886680)) (.spT (.lf 26324353 26324353) (.lf 28848229 28872594))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14729837 14729837) (.lf 15993522 16006310)) (.spT (.lf 14729418 14729418) (.lf 15993522 16006310))) (.lf 21170263 21170263)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14729020 14729020) (.lf 15993522 16006310)) (.spT (.lf 14728645 14728645) (.lf 15993522 16006310))) (.lf 21169121 21169121)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_196_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26322775 26322775) (.lf 28848229 28875103)) (.spT (.lf 26321355 26321355) (.lf 28848229 28875103))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_196 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14736595 14736595) (.lf 15993522 16012587)) (.spT (.lf 14735910 14735910) (.lf 15993522 16012587))) (.lf 21179786 21179786)) (.spT (.spC (.spT (.lf 14735247 14735247) (.lf 15993522 16011330)) (.spT (.lf 14734607 14734607) (.lf 15993522 16011330))) (.lf 21177881 21177881))) (.spC (.spT (.lf 26334615 26334615) (.lf 28862315 28898256)) (.spT (.lf 26332246 26332246) (.lf 28862315 28898256)))) (.spT (.spC (.spT (.spC (.spT (.lf 14733988 14733988) (.lf 15993522 16010077)) (.spT (.lf 14733392 14733392) (.lf 15993522 16010077))) (.lf 21176103 21176103)) (.spT (.spC (.spT (.lf 14732818 14732818) (.lf 15993522 16008820)) (.spT (.lf 14732266 14732266) (.lf 15993522 16008820))) (.lf 21174452 21174452))) (.spC (.spT (.lf 26330035 26330035) (.lf 28848229 28886680)) (.spT (.lf 26327983 26327983) (.lf 28848229 28886680))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14731736 14731736) (.lf 15993522 16008820)) (.spT (.lf 14731228 14731228) (.lf 15993522 16008820))) (.lf 21172929 21172929)) (.spT (.spC (.spT (.lf 14730742 14730742) (.lf 15993522 16008820)) (.spT (.lf 14730278 14730278) (.lf 15993522 16008820))) (.lf 21171533 21171533))) (.spC (.spT (.lf 26326089 26326089) (.lf 28848229 28886680)) (.spT (.lf 26324353 26324353) (.lf 28848229 28872594)))) (.spT (.spC (.spT (.spC (.spT (.lf 14729837 14729837) (.lf 15993522 16006310)) (.spT (.lf 14729418 14729418) (.lf 15993522 16006310))) (.lf 21170263 21170263)) (.spT (.spC (.spT (.lf 14729020 14729020) (.lf 15993522 16006310)) (.spT (.lf 14728645 14728645) (.lf 15993522 16006310))) (.lf 21169121 21169121))) (.spC (.spT (.lf 26322775 26322775) (.lf 28848229 28875103)) (.spT (.lf 26321355 26321355) (.lf 28848229 28875103)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩) (by decide +kernel) c4_B0d_sub_196_p0 c4_B0d_sub_196_p1) c4_B0d_sub_196_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩) (by decide +kernel) c4_B0d_sub_196_p3 c4_B0d_sub_196_p4) c4_B0d_sub_196_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩) (by decide +kernel) c4_B0d_sub_196_p6 c4_B0d_sub_196_p7) c4_B0d_sub_196_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩) (by decide +kernel) c4_B0d_sub_196_p9 c4_B0d_sub_196_p10) c4_B0d_sub_196_p11)))

private theorem c4_B0d_sub_197_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14728292 14728292) (.lf 15993522 16006310)) (.spT (.lf 14727961 14727961) (.lf 15993522 16006310))) (.lf 21168106 21168106)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14727652 14727652) (.lf 15993518 15998501)) (.spT (.lf 14727365 14727365) (.lf 15993518 15998501))) (.lf 21167218 21167218)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26320093 26320093) (.lf 28848229 28875103)) (.spT (.lf 26318988 26318988) (.lf 28848229 28861017))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14727100 14727100) (.lf 15993522 15997243)) (.spT (.lf 14726858 14726858) (.lf 15993522 15997243))) (.lf 21166457 21166457)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14726637 14726637) (.lf 15993522 15997243)) (.spT (.lf 14726438 14726438) (.lf 15993522 15997243))) (.lf 21165823 21165823)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26318042 26318042) (.lf 28848229 28861017)) (.spT (.lf 26317254 26317254) (.lf 28848229 28861017))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14726262 14726262) (.lf 15993522 15994734)) (.spT (.lf 14726108 14726108) (.lf 15993522 15994734))) (.lf 21165316 21165316)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14725975 14725975) (.lf 15993522 15994734)) (.spT (.lf 14725865 14725865) (.lf 15993522 15994734))) (.lf 21164935 21164935)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26316623 26316623) (.lf 28848229 28863527)) (.spT (.lf 26316150 26316150) (.lf 28848229 28863527))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14725777 14725777) (.lf 15993522 15994734)) (.spT (.lf 14725710 14725710) (.lf 15993522 15994734))) (.lf 21164682 21164682)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14725666 14725666) (.lf 15993522 15994734)) (.spT (.lf 14725644 14725644) (.lf 15993522 15994734))) (.lf 21164555 21164555)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_197_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26315834 26315834) (.lf 28848229 28849441)) (.spT (.lf 26315677 26315677) (.lf 28848229 28849441))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_197 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14728292 14728292) (.lf 15993522 16006310)) (.spT (.lf 14727961 14727961) (.lf 15993522 16006310))) (.lf 21168106 21168106)) (.spT (.spC (.spT (.lf 14727652 14727652) (.lf 15993518 15998501)) (.spT (.lf 14727365 14727365) (.lf 15993518 15998501))) (.lf 21167218 21167218))) (.spC (.spT (.lf 26320093 26320093) (.lf 28848229 28875103)) (.spT (.lf 26318988 26318988) (.lf 28848229 28861017)))) (.spT (.spC (.spT (.spC (.spT (.lf 14727100 14727100) (.lf 15993522 15997243)) (.spT (.lf 14726858 14726858) (.lf 15993522 15997243))) (.lf 21166457 21166457)) (.spT (.spC (.spT (.lf 14726637 14726637) (.lf 15993522 15997243)) (.spT (.lf 14726438 14726438) (.lf 15993522 15997243))) (.lf 21165823 21165823))) (.spC (.spT (.lf 26318042 26318042) (.lf 28848229 28861017)) (.spT (.lf 26317254 26317254) (.lf 28848229 28861017))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14726262 14726262) (.lf 15993522 15994734)) (.spT (.lf 14726108 14726108) (.lf 15993522 15994734))) (.lf 21165316 21165316)) (.spT (.spC (.spT (.lf 14725975 14725975) (.lf 15993522 15994734)) (.spT (.lf 14725865 14725865) (.lf 15993522 15994734))) (.lf 21164935 21164935))) (.spC (.spT (.lf 26316623 26316623) (.lf 28848229 28863527)) (.spT (.lf 26316150 26316150) (.lf 28848229 28863527)))) (.spT (.spC (.spT (.spC (.spT (.lf 14725777 14725777) (.lf 15993522 15994734)) (.spT (.lf 14725710 14725710) (.lf 15993522 15994734))) (.lf 21164682 21164682)) (.spT (.spC (.spT (.lf 14725666 14725666) (.lf 15993522 15994734)) (.spT (.lf 14725644 14725644) (.lf 15993522 15994734))) (.lf 21164555 21164555))) (.spC (.spT (.lf 26315834 26315834) (.lf 28848229 28849441)) (.spT (.lf 26315677 26315677) (.lf 28848229 28849441)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩) (by decide +kernel) c4_B0d_sub_197_p0 c4_B0d_sub_197_p1) c4_B0d_sub_197_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩) (by decide +kernel) c4_B0d_sub_197_p3 c4_B0d_sub_197_p4) c4_B0d_sub_197_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩) (by decide +kernel) c4_B0d_sub_197_p6 c4_B0d_sub_197_p7) c4_B0d_sub_197_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩) (by decide +kernel) c4_B0d_sub_197_p9 c4_B0d_sub_197_p10) c4_B0d_sub_197_p11)))

private theorem c4_B0d_sub_198_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41200823 41200823) (.lf 46268064 46817819)) (.spT (.lf 41134457 41134457) (.lf 46200321 46750077))) (.spC (.spT (.lf 41069387 41069387) (.lf 46132711 46659918)) (.spT (.lf 41005600 41005600) (.lf 46065167 46592374)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_198_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40943083 40943083) (.lf 46020235 46525038)) (.spT (.lf 40881825 40881825) (.lf 45952889 46435242))) (.spC (.spT (.lf 40821812 40821812) (.lf 45885673 46368070)) (.spT (.lf 40763034 40763034) (.lf 45818523 46300921)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_198_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40705478 40705478) (.lf 45750922 46233122)) (.spT (.lf 40649134 40649134) (.lf 45706266 46166137))) (.spC (.spT (.lf 40593991 40593991) (.lf 45639444 46099304)) (.spT (.lf 40540039 40540039) (.lf 45594896 46032482)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_198_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40487266 40487266) (.lf 45528139 45965725)) (.spT (.lf 40435664 40435664) (.lf 45483699 45899066))) (.spC (.spT (.lf 40385222 40385222) (.lf 45417127 45832494)) (.spT (.lf 40335931 40335931) (.lf 45372774 45788141)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_198_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40287782 40287782) (.lf 45330579 45723873)) (.spT (.lf 40240765 40240765) (.lf 45264209 45657503))) (.spC (.spT (.lf 40194872 40194872) (.lf 45220049 45613300)) (.spT (.lf 40150095 40150095) (.lf 45175889 45547059)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_198_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40106425 40106425) (.lf 45131826 45502985)) (.spT (.lf 40063855 40063855) (.lf 45087773 45436906))) (.spC (.spT (.lf 40022376 40022376) (.lf 45043753 45392864)) (.spT (.lf 39981981 39981981) (.lf 45021759 45348876)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_198_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39942663 39942663) (.lf 44978155 45305380)) (.spT (.lf 39904415 39904415) (.lf 44934252 45239526))) (.spC (.spT (.lf 39867229 39867229) (.lf 44890393 45195666)) (.spT (.lf 39831099 39831099) (.lf 44846576 45151849)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_198_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39796019 39796019) (.lf 44824763 45108128)) (.spT (.lf 39761983 39761983) (.lf 44781011 45064376))) (.spC (.spT (.lf 39728984 39728984) (.lf 44759134 45020633)) (.spT (.lf 39697016 39697016) (.lf 44715445 44976945)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_198 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41200823 41200823) (.lf 46268064 46817819)) (.spT (.lf 41134457 41134457) (.lf 46200321 46750077))) (.spC (.spT (.lf 41069387 41069387) (.lf 46132711 46659918)) (.spT (.lf 41005600 41005600) (.lf 46065167 46592374)))) (.spC (.spC (.spT (.lf 40943083 40943083) (.lf 46020235 46525038)) (.spT (.lf 40881825 40881825) (.lf 45952889 46435242))) (.spC (.spT (.lf 40821812 40821812) (.lf 45885673 46368070)) (.spT (.lf 40763034 40763034) (.lf 45818523 46300921))))) (.spC (.spC (.spC (.spT (.lf 40705478 40705478) (.lf 45750922 46233122)) (.spT (.lf 40649134 40649134) (.lf 45706266 46166137))) (.spC (.spT (.lf 40593991 40593991) (.lf 45639444 46099304)) (.spT (.lf 40540039 40540039) (.lf 45594896 46032482)))) (.spC (.spC (.spT (.lf 40487266 40487266) (.lf 45528139 45965725)) (.spT (.lf 40435664 40435664) (.lf 45483699 45899066))) (.spC (.spT (.lf 40385222 40385222) (.lf 45417127 45832494)) (.spT (.lf 40335931 40335931) (.lf 45372774 45788141)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40287782 40287782) (.lf 45330579 45723873)) (.spT (.lf 40240765 40240765) (.lf 45264209 45657503))) (.spC (.spT (.lf 40194872 40194872) (.lf 45220049 45613300)) (.spT (.lf 40150095 40150095) (.lf 45175889 45547059)))) (.spC (.spC (.spT (.lf 40106425 40106425) (.lf 45131826 45502985)) (.spT (.lf 40063855 40063855) (.lf 45087773 45436906))) (.spC (.spT (.lf 40022376 40022376) (.lf 45043753 45392864)) (.spT (.lf 39981981 39981981) (.lf 45021759 45348876))))) (.spC (.spC (.spC (.spT (.lf 39942663 39942663) (.lf 44978155 45305380)) (.spT (.lf 39904415 39904415) (.lf 44934252 45239526))) (.spC (.spT (.lf 39867229 39867229) (.lf 44890393 45195666)) (.spT (.lf 39831099 39831099) (.lf 44846576 45151849)))) (.spC (.spC (.spT (.lf 39796019 39796019) (.lf 44824763 45108128)) (.spT (.lf 39761983 39761983) (.lf 44781011 45064376))) (.spC (.spT (.lf 39728984 39728984) (.lf 44759134 45020633)) (.spT (.lf 39697016 39697016) (.lf 44715445 44976945))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B0d_sub_198_p0 c4_B0d_sub_198_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B0d_sub_198_p2 c4_B0d_sub_198_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B0d_sub_198_p4 c4_B0d_sub_198_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B0d_sub_198_p6 c4_B0d_sub_198_p7)))

private theorem c4_B0d_sub_199_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39666075 39666075) (.lf 44697603 44960252)) (.spT (.lf 39636154 39636154) (.lf 44653975 44916623))) (.spC (.spT (.lf 39607248 39607248) (.lf 44632192 44873048)) (.spT (.lf 39579352 39579352) (.lf 44610410 44829483)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_199_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39552462 39552462) (.lf 44588627 44807711)) (.spT (.lf 39526573 39526573) (.lf 44545105 44764189))) (.spC (.spT (.lf 39501679 39501679) (.lf 44523365 44742438)) (.spT (.lf 39477778 39477778) (.lf 44501625 44698959)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_199_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39454864 39454864) (.lf 44479906 44677293)) (.spT (.lf 39432934 39432934) (.lf 44458187 44633855))) (.spC (.spT (.lf 39411985 39411985) (.lf 44436490 44612158)) (.spT (.lf 39392011 39392011) (.lf 44436490 44590460)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_199_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39373011 39373011) (.lf 44414814 44568763)) (.spT (.lf 39354981 39354981) (.lf 44393137 44547086))) (.spC (.spT (.lf 39337917 39337917) (.lf 44371461 44525399)) (.spT (.lf 39321817 39321817) (.lf 44371461 44503734)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_199_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39306678 39306678) (.lf 44350123 44482511)) (.spT (.lf 39292498 39292498) (.lf 44350123 44460856))) (.spC (.spT (.lf 39279274 39279274) (.lf 44328478 44439211)) (.spT (.lf 39267003 39267003) (.lf 44328478 44417566)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_199_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39255685 39255685) (.lf 44306844 44395943)) (.spT (.lf 39245316 39245316) (.lf 44306844 44395943))) (.spC (.spT (.lf 39235896 39235896) (.lf 44306833 44374298)) (.spT (.lf 39227422 39227422) (.lf 44285209 44352674)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_199_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39219893 39219893) (.lf 44285209 44352653)) (.spT (.lf 39213308 39213308) (.lf 44285209 44331030))) (.spC (.spT (.lf 39207666 39207666) (.lf 44285209 44331030)) (.spT (.lf 39202966 39202966) (.lf 44285209 44309406)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_199_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39199206 39199206) (.lf 44285209 44309406)) (.spT (.lf 39196387 39196387) (.lf 44285209 44309406))) (.spC (.spT (.lf 39194508 39194508) (.lf 44285209 44287782)) (.spT (.lf 39193569 39193569) (.lf 44285209 44287782)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_199 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39666075 39666075) (.lf 44697603 44960252)) (.spT (.lf 39636154 39636154) (.lf 44653975 44916623))) (.spC (.spT (.lf 39607248 39607248) (.lf 44632192 44873048)) (.spT (.lf 39579352 39579352) (.lf 44610410 44829483)))) (.spC (.spC (.spT (.lf 39552462 39552462) (.lf 44588627 44807711)) (.spT (.lf 39526573 39526573) (.lf 44545105 44764189))) (.spC (.spT (.lf 39501679 39501679) (.lf 44523365 44742438)) (.spT (.lf 39477778 39477778) (.lf 44501625 44698959))))) (.spC (.spC (.spC (.spT (.lf 39454864 39454864) (.lf 44479906 44677293)) (.spT (.lf 39432934 39432934) (.lf 44458187 44633855))) (.spC (.spT (.lf 39411985 39411985) (.lf 44436490 44612158)) (.spT (.lf 39392011 39392011) (.lf 44436490 44590460)))) (.spC (.spC (.spT (.lf 39373011 39373011) (.lf 44414814 44568763)) (.spT (.lf 39354981 39354981) (.lf 44393137 44547086))) (.spC (.spT (.lf 39337917 39337917) (.lf 44371461 44525399)) (.spT (.lf 39321817 39321817) (.lf 44371461 44503734)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39306678 39306678) (.lf 44350123 44482511)) (.spT (.lf 39292498 39292498) (.lf 44350123 44460856))) (.spC (.spT (.lf 39279274 39279274) (.lf 44328478 44439211)) (.spT (.lf 39267003 39267003) (.lf 44328478 44417566)))) (.spC (.spC (.spT (.lf 39255685 39255685) (.lf 44306844 44395943)) (.spT (.lf 39245316 39245316) (.lf 44306844 44395943))) (.spC (.spT (.lf 39235896 39235896) (.lf 44306833 44374298)) (.spT (.lf 39227422 39227422) (.lf 44285209 44352674))))) (.spC (.spC (.spC (.spT (.lf 39219893 39219893) (.lf 44285209 44352653)) (.spT (.lf 39213308 39213308) (.lf 44285209 44331030))) (.spC (.spT (.lf 39207666 39207666) (.lf 44285209 44331030)) (.spT (.lf 39202966 39202966) (.lf 44285209 44309406)))) (.spC (.spC (.spT (.lf 39199206 39199206) (.lf 44285209 44309406)) (.spT (.lf 39196387 39196387) (.lf 44285209 44309406))) (.spC (.spT (.lf 39194508 39194508) (.lf 44285209 44287782)) (.spT (.lf 39193569 39193569) (.lf 44285209 44287782))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B0d_sub_199_p0 c4_B0d_sub_199_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B0d_sub_199_p2 c4_B0d_sub_199_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B0d_sub_199_p4 c4_B0d_sub_199_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B0d_sub_199_p6 c4_B0d_sub_199_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14736595 14736595) (.lf 15993522 16012587)) (.spT (.lf 14735910 14735910) (.lf 15993522 16012587))) (.lf 21179786 21179786)) (.spT (.spC (.spT (.lf 14735247 14735247) (.lf 15993522 16011330)) (.spT (.lf 14734607 14734607) (.lf 15993522 16011330))) (.lf 21177881 21177881))) (.spC (.spT (.lf 26334615 26334615) (.lf 28862315 28898256)) (.spT (.lf 26332246 26332246) (.lf 28862315 28898256)))) (.spT (.spC (.spT (.spC (.spT (.lf 14733988 14733988) (.lf 15993522 16010077)) (.spT (.lf 14733392 14733392) (.lf 15993522 16010077))) (.lf 21176103 21176103)) (.spT (.spC (.spT (.lf 14732818 14732818) (.lf 15993522 16008820)) (.spT (.lf 14732266 14732266) (.lf 15993522 16008820))) (.lf 21174452 21174452))) (.spC (.spT (.lf 26330035 26330035) (.lf 28848229 28886680)) (.spT (.lf 26327983 26327983) (.lf 28848229 28886680))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14731736 14731736) (.lf 15993522 16008820)) (.spT (.lf 14731228 14731228) (.lf 15993522 16008820))) (.lf 21172929 21172929)) (.spT (.spC (.spT (.lf 14730742 14730742) (.lf 15993522 16008820)) (.spT (.lf 14730278 14730278) (.lf 15993522 16008820))) (.lf 21171533 21171533))) (.spC (.spT (.lf 26326089 26326089) (.lf 28848229 28886680)) (.spT (.lf 26324353 26324353) (.lf 28848229 28872594)))) (.spT (.spC (.spT (.spC (.spT (.lf 14729837 14729837) (.lf 15993522 16006310)) (.spT (.lf 14729418 14729418) (.lf 15993522 16006310))) (.lf 21170263 21170263)) (.spT (.spC (.spT (.lf 14729020 14729020) (.lf 15993522 16006310)) (.spT (.lf 14728645 14728645) (.lf 15993522 16006310))) (.lf 21169121 21169121))) (.spC (.spT (.lf 26322775 26322775) (.lf 28848229 28875103)) (.spT (.lf 26321355 26321355) (.lf 28848229 28875103)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14728292 14728292) (.lf 15993522 16006310)) (.spT (.lf 14727961 14727961) (.lf 15993522 16006310))) (.lf 21168106 21168106)) (.spT (.spC (.spT (.lf 14727652 14727652) (.lf 15993518 15998501)) (.spT (.lf 14727365 14727365) (.lf 15993518 15998501))) (.lf 21167218 21167218))) (.spC (.spT (.lf 26320093 26320093) (.lf 28848229 28875103)) (.spT (.lf 26318988 26318988) (.lf 28848229 28861017)))) (.spT (.spC (.spT (.spC (.spT (.lf 14727100 14727100) (.lf 15993522 15997243)) (.spT (.lf 14726858 14726858) (.lf 15993522 15997243))) (.lf 21166457 21166457)) (.spT (.spC (.spT (.lf 14726637 14726637) (.lf 15993522 15997243)) (.spT (.lf 14726438 14726438) (.lf 15993522 15997243))) (.lf 21165823 21165823))) (.spC (.spT (.lf 26318042 26318042) (.lf 28848229 28861017)) (.spT (.lf 26317254 26317254) (.lf 28848229 28861017))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14726262 14726262) (.lf 15993522 15994734)) (.spT (.lf 14726108 14726108) (.lf 15993522 15994734))) (.lf 21165316 21165316)) (.spT (.spC (.spT (.lf 14725975 14725975) (.lf 15993522 15994734)) (.spT (.lf 14725865 14725865) (.lf 15993522 15994734))) (.lf 21164935 21164935))) (.spC (.spT (.lf 26316623 26316623) (.lf 28848229 28863527)) (.spT (.lf 26316150 26316150) (.lf 28848229 28863527)))) (.spT (.spC (.spT (.spC (.spT (.lf 14725777 14725777) (.lf 15993522 15994734)) (.spT (.lf 14725710 14725710) (.lf 15993522 15994734))) (.lf 21164682 21164682)) (.spT (.spC (.spT (.lf 14725666 14725666) (.lf 15993522 15994734)) (.spT (.lf 14725644 14725644) (.lf 15993522 15994734))) (.lf 21164555 21164555))) (.spC (.spT (.lf 26315834 26315834) (.lf 28848229 28849441)) (.spT (.lf 26315677 26315677) (.lf 28848229 28849441)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41200823 41200823) (.lf 46268064 46817819)) (.spT (.lf 41134457 41134457) (.lf 46200321 46750077))) (.spC (.spT (.lf 41069387 41069387) (.lf 46132711 46659918)) (.spT (.lf 41005600 41005600) (.lf 46065167 46592374)))) (.spC (.spC (.spT (.lf 40943083 40943083) (.lf 46020235 46525038)) (.spT (.lf 40881825 40881825) (.lf 45952889 46435242))) (.spC (.spT (.lf 40821812 40821812) (.lf 45885673 46368070)) (.spT (.lf 40763034 40763034) (.lf 45818523 46300921))))) (.spC (.spC (.spC (.spT (.lf 40705478 40705478) (.lf 45750922 46233122)) (.spT (.lf 40649134 40649134) (.lf 45706266 46166137))) (.spC (.spT (.lf 40593991 40593991) (.lf 45639444 46099304)) (.spT (.lf 40540039 40540039) (.lf 45594896 46032482)))) (.spC (.spC (.spT (.lf 40487266 40487266) (.lf 45528139 45965725)) (.spT (.lf 40435664 40435664) (.lf 45483699 45899066))) (.spC (.spT (.lf 40385222 40385222) (.lf 45417127 45832494)) (.spT (.lf 40335931 40335931) (.lf 45372774 45788141)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40287782 40287782) (.lf 45330579 45723873)) (.spT (.lf 40240765 40240765) (.lf 45264209 45657503))) (.spC (.spT (.lf 40194872 40194872) (.lf 45220049 45613300)) (.spT (.lf 40150095 40150095) (.lf 45175889 45547059)))) (.spC (.spC (.spT (.lf 40106425 40106425) (.lf 45131826 45502985)) (.spT (.lf 40063855 40063855) (.lf 45087773 45436906))) (.spC (.spT (.lf 40022376 40022376) (.lf 45043753 45392864)) (.spT (.lf 39981981 39981981) (.lf 45021759 45348876))))) (.spC (.spC (.spC (.spT (.lf 39942663 39942663) (.lf 44978155 45305380)) (.spT (.lf 39904415 39904415) (.lf 44934252 45239526))) (.spC (.spT (.lf 39867229 39867229) (.lf 44890393 45195666)) (.spT (.lf 39831099 39831099) (.lf 44846576 45151849)))) (.spC (.spC (.spT (.lf 39796019 39796019) (.lf 44824763 45108128)) (.spT (.lf 39761983 39761983) (.lf 44781011 45064376))) (.spC (.spT (.lf 39728984 39728984) (.lf 44759134 45020633)) (.spT (.lf 39697016 39697016) (.lf 44715445 44976945))))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39666075 39666075) (.lf 44697603 44960252)) (.spT (.lf 39636154 39636154) (.lf 44653975 44916623))) (.spC (.spT (.lf 39607248 39607248) (.lf 44632192 44873048)) (.spT (.lf 39579352 39579352) (.lf 44610410 44829483)))) (.spC (.spC (.spT (.lf 39552462 39552462) (.lf 44588627 44807711)) (.spT (.lf 39526573 39526573) (.lf 44545105 44764189))) (.spC (.spT (.lf 39501679 39501679) (.lf 44523365 44742438)) (.spT (.lf 39477778 39477778) (.lf 44501625 44698959))))) (.spC (.spC (.spC (.spT (.lf 39454864 39454864) (.lf 44479906 44677293)) (.spT (.lf 39432934 39432934) (.lf 44458187 44633855))) (.spC (.spT (.lf 39411985 39411985) (.lf 44436490 44612158)) (.spT (.lf 39392011 39392011) (.lf 44436490 44590460)))) (.spC (.spC (.spT (.lf 39373011 39373011) (.lf 44414814 44568763)) (.spT (.lf 39354981 39354981) (.lf 44393137 44547086))) (.spC (.spT (.lf 39337917 39337917) (.lf 44371461 44525399)) (.spT (.lf 39321817 39321817) (.lf 44371461 44503734)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39306678 39306678) (.lf 44350123 44482511)) (.spT (.lf 39292498 39292498) (.lf 44350123 44460856))) (.spC (.spT (.lf 39279274 39279274) (.lf 44328478 44439211)) (.spT (.lf 39267003 39267003) (.lf 44328478 44417566)))) (.spC (.spC (.spT (.lf 39255685 39255685) (.lf 44306844 44395943)) (.spT (.lf 39245316 39245316) (.lf 44306844 44395943))) (.spC (.spT (.lf 39235896 39235896) (.lf 44306833 44374298)) (.spT (.lf 39227422 39227422) (.lf 44285209 44352674))))) (.spC (.spC (.spC (.spT (.lf 39219893 39219893) (.lf 44285209 44352653)) (.spT (.lf 39213308 39213308) (.lf 44285209 44331030))) (.spC (.spT (.lf 39207666 39207666) (.lf 44285209 44331030)) (.spT (.lf 39202966 39202966) (.lf 44285209 44309406)))) (.spC (.spC (.spT (.lf 39199206 39199206) (.lf 44285209 44309406)) (.spT (.lf 39196387 39196387) (.lf 44285209 44309406))) (.spC (.spT (.lf 39194508 39194508) (.lf 44285209 44287782)) (.spT (.lf 39193569 39193569) (.lf 44285209 44287782))))))) = true) :=
  ⟨c4_B0d_sub_196, c4_B0d_sub_197, c4_B0d_sub_198, c4_B0d_sub_199⟩

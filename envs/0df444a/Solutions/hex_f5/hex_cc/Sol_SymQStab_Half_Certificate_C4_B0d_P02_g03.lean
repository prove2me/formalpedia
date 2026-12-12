-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:42:36.979744+00:00
-- url     : https://prove2.me/submissions/e95ccd5b-786a-48a8-8ca0-9c2888616beb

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

private theorem c4_B0d_sub_50_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 99977325 107574622) (.lf 99977325 107574622)) (.lf 139491671 139491671)) (.spT (.spC (.lf 99666732 107147111) (.lf 99666732 107147111)) (.lf 139720947 139720947))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 99812657 107233238) (.lf 99812657 107233238)) (.lf 140001304 140001304)) (.spT (.spC (.lf 100007794 107367507) (.lf 100007794 107367507)) (.lf 140322947 140322947))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.lf 100105773 107394863) (.spT (.lf 94515802 94515802) (.lf 100154725 107443814))) (.lf 140678168 140678168)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94556608 94556608) (.lf 100203317 107479531)) (.spT (.lf 94604874 94604874) (.lf 100350531 107577674))) (.lf 141060836 141060836)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94660004 94660004) (.lf 100447859 107603592)) (.spT (.lf 94721455 94721455) (.lf 100497074 107652807))) (.lf 141466032 141466032)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94788736 94788736) (.lf 100673417 107775310)) (.spT (.lf 94861400 94861400) (.lf 100771635 107922637))) (.lf 141889768 141889768)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94939039 94939039) (.lf 100867281 107955898)) (.spT (.lf 95021282 95021282) (.lf 100965785 108054401))) (.lf 142328794 142328794)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95107790 95107790) (.lf 101113828 108147883)) (.spT (.lf 95198251 95198251) (.lf 101262017 108246675))) (.lf 142780438 142780438)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95292380 95292380) (.lf 101360955 108380694)) (.spT (.lf 95389917 95389917) (.lf 101460037 108479776))) (.lf 143242493 143242493)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95490621 95490621) (.lf 101608491 108613347)) (.spT (.lf 95594269 95594269) (.lf 101757623 108712768))) (.lf 143713124 143713124)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95700659 95700659) (.lf 101905533 108854878)) (.spT (.lf 95809601 95809601) (.lf 102055100 109004446))) (.lf 144190799 144190799)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95920921 95920921) (.lf 102254695 109138974)) (.spT (.lf 96034458 96034458) (.lf 102354749 109239027))) (.lf 144674233 144674233)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p12 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 96150064 96150064) (.lf 102504341 109382497)) (.spT (.lf 96267600 96267600) (.lf 102654935 109533091))) (.lf 145162342 145162342)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_50_p13 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 96386937 96386937) (.lf 102782326 109668846)) (.spT (.lf 96507957 96507957) (.lf 102982877 109769122))) (.lf 145654213 145654213)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_50 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 99977325 107574622) (.lf 99977325 107574622)) (.lf 139491671 139491671)) (.spT (.spC (.lf 99666732 107147111) (.lf 99666732 107147111)) (.lf 139720947 139720947))) (.spC (.spT (.spC (.lf 99812657 107233238) (.lf 99812657 107233238)) (.lf 140001304 140001304)) (.spT (.spC (.lf 100007794 107367507) (.lf 100007794 107367507)) (.lf 140322947 140322947)))) (.spC (.spC (.spT (.spC (.lf 100105773 107394863) (.spT (.lf 94515802 94515802) (.lf 100154725 107443814))) (.lf 140678168 140678168)) (.spT (.spC (.spT (.lf 94556608 94556608) (.lf 100203317 107479531)) (.spT (.lf 94604874 94604874) (.lf 100350531 107577674))) (.lf 141060836 141060836))) (.spC (.spT (.spC (.spT (.lf 94660004 94660004) (.lf 100447859 107603592)) (.spT (.lf 94721455 94721455) (.lf 100497074 107652807))) (.lf 141466032 141466032)) (.spT (.spC (.spT (.lf 94788736 94788736) (.lf 100673417 107775310)) (.spT (.lf 94861400 94861400) (.lf 100771635 107922637))) (.lf 141889768 141889768))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 94939039 94939039) (.lf 100867281 107955898)) (.spT (.lf 95021282 95021282) (.lf 100965785 108054401))) (.lf 142328794 142328794)) (.spT (.spC (.spT (.lf 95107790 95107790) (.lf 101113828 108147883)) (.spT (.lf 95198251 95198251) (.lf 101262017 108246675))) (.lf 142780438 142780438))) (.spC (.spT (.spC (.spT (.lf 95292380 95292380) (.lf 101360955 108380694)) (.spT (.lf 95389917 95389917) (.lf 101460037 108479776))) (.lf 143242493 143242493)) (.spT (.spC (.spT (.lf 95490621 95490621) (.lf 101608491 108613347)) (.spT (.lf 95594269 95594269) (.lf 101757623 108712768))) (.lf 143713124 143713124)))) (.spC (.spC (.spT (.spC (.spT (.lf 95700659 95700659) (.lf 101905533 108854878)) (.spT (.lf 95809601 95809601) (.lf 102055100 109004446))) (.lf 144190799 144190799)) (.spT (.spC (.spT (.lf 95920921 95920921) (.lf 102254695 109138974)) (.spT (.lf 96034458 96034458) (.lf 102354749 109239027))) (.lf 144674233 144674233))) (.spC (.spT (.spC (.spT (.lf 96150064 96150064) (.lf 102504341 109382497)) (.spT (.lf 96267600 96267600) (.lf 102654935 109533091))) (.lf 145162342 145162342)) (.spT (.spC (.spT (.lf 96386937 96386937) (.lf 102782326 109668846)) (.spT (.lf 96507957 96507957) (.lf 102982877 109769122))) (.lf 145654213 145654213)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B0d_sub_50_p0 c4_B0d_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B0d_sub_50_p2 c4_B0d_sub_50_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B0d_sub_50_p4 c4_B0d_sub_50_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B0d_sub_50_p6 c4_B0d_sub_50_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B0d_sub_50_p8 c4_B0d_sub_50_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B0d_sub_50_p10 c4_B0d_sub_50_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B0d_sub_50_p12 c4_B0d_sub_50_p13))))

private theorem c4_B0d_sub_51_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 175415512 175415512) (.lf 184496982 202742681)) (.spT (.lf 175908942 175908942) (.lf 185306574 203462318))) (.spC (.lf 251606481 281209787) (.lf 251606481 281209787))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_51_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 176447081 176447081) (.lf 185854247 203912454)) (.spT (.lf 177020537 177020537) (.lf 186580240 204547698))) (.lf 253828717 283163345)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_51_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 177621980 177621980) (.lf 187311100 205215817)) (.spT (.lf 178245628 178245628) (.lf 188043499 205856666))) (.lf 256068468 285349107)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_51_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 178886880 178886880) (.lf 188964389 206691473)) (.spT (.lf 179542045 179542045) (.lf 189703976 207338611))) (.lf 273055733 273055733)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_51_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 180208143 180208143) (.lf 190634676 208123124)) (.spT (.lf 180882753 180882753) (.lf 191287535 208869248))) (.lf 275522844 275522844)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_51_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 181563897 181563897) (.lf 192130219 209724357)) (.spT (.lf 182249952 182249952) (.lf 192882933 210477070))) (.lf 277980303 277980303)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_51_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 182939581 182939581) (.lf 193822227 211183234)) (.spT (.lf 183631681 183631681) (.lf 194581569 211942576))) (.lf 280419172 280419172)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_51_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 184325337 184325337) (.lf 195342589 212751660)) (.spT (.lf 185019789 185019789) (.lf 196204394 213517710))) (.lf 282834122 282834122)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_51 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 175415512 175415512) (.lf 184496982 202742681)) (.spT (.lf 175908942 175908942) (.lf 185306574 203462318))) (.spC (.lf 251606481 281209787) (.lf 251606481 281209787))) (.spT (.spC (.spT (.lf 176447081 176447081) (.lf 185854247 203912454)) (.spT (.lf 177020537 177020537) (.lf 186580240 204547698))) (.lf 253828717 283163345))) (.spC (.spT (.spC (.spT (.lf 177621980 177621980) (.lf 187311100 205215817)) (.spT (.lf 178245628 178245628) (.lf 188043499 205856666))) (.lf 256068468 285349107)) (.spT (.spC (.spT (.lf 178886880 178886880) (.lf 188964389 206691473)) (.spT (.lf 179542045 179542045) (.lf 189703976 207338611))) (.lf 273055733 273055733)))) (.spC (.spC (.spT (.spC (.spT (.lf 180208143 180208143) (.lf 190634676 208123124)) (.spT (.lf 180882753 180882753) (.lf 191287535 208869248))) (.lf 275522844 275522844)) (.spT (.spC (.spT (.lf 181563897 181563897) (.lf 192130219 209724357)) (.spT (.lf 182249952 182249952) (.lf 192882933 210477070))) (.lf 277980303 277980303))) (.spC (.spT (.spC (.spT (.lf 182939581 182939581) (.lf 193822227 211183234)) (.spT (.lf 183631681 183631681) (.lf 194581569 211942576))) (.lf 280419172 280419172)) (.spT (.spC (.spT (.lf 184325337 184325337) (.lf 195342589 212751660)) (.spT (.lf 185019789 185019789) (.lf 196204394 213517710))) (.lf 282834122 282834122))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B0d_sub_51_p0 c4_B0d_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B0d_sub_51_p2 c4_B0d_sub_51_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B0d_sub_51_p4 c4_B0d_sub_51_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B0d_sub_51_p6 c4_B0d_sub_51_p7)))

private theorem c4_B0d_sub_52_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 318209929 361044759) (.lf 349621210 400650287)) (.spT (.lf 320579124 364355729) (.lf 353742481 404428119))) (.spC (.lf 480306224 568096027) (.lf 480306224 568096027))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_52_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 324045226 367547457) (.lf 357567146 408053111)) (.spT (.lf 327865013 370578315) (.lf 361782083 412268048))) (.spC (.lf 491222274 579044254) (.lf 491222274 579044254))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_52_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 331085660 373687358) (.lf 365335901 415786612)) (.spT (.lf 334503948 377565909) (.lf 369107805 419378902))) (.spC (.lf 502388419 590664615) (.lf 502388419 590664615))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_52_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 337947922 380772288) (.lf 372908051 423015778)) (.spT (.lf 341101659 384041214) (.lf 376388038 426678922))) (.lf 514034063 600976737)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_52 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 318209929 361044759) (.lf 349621210 400650287)) (.spT (.lf 320579124 364355729) (.lf 353742481 404428119))) (.spC (.lf 480306224 568096027) (.lf 480306224 568096027))) (.spT (.spC (.spT (.lf 324045226 367547457) (.lf 357567146 408053111)) (.spT (.lf 327865013 370578315) (.lf 361782083 412268048))) (.spC (.lf 491222274 579044254) (.lf 491222274 579044254)))) (.spC (.spT (.spC (.spT (.lf 331085660 373687358) (.lf 365335901 415786612)) (.spT (.lf 334503948 377565909) (.lf 369107805 419378902))) (.spC (.lf 502388419 590664615) (.lf 502388419 590664615))) (.spT (.spC (.spT (.lf 337947922 380772288) (.lf 372908051 423015778)) (.spT (.lf 341101659 384041214) (.lf 376388038 426678922))) (.lf 514034063 600976737)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B0d_sub_52_p0 c4_B0d_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B0d_sub_52_p2 c4_B0d_sub_52_p3))

private theorem c4_B0d_sub_53_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 605789318 740593731) (.lf 665588264 828992173)) (.spT (.lf 619015619 755408322) (.lf 683051718 846126128))) (.spC (.lf 914264453 1214497056) (.lf 914264453 1214497056))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_53_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 633434831 770441458) (.lf 698962572 863272425)) (.spT (.lf 647177993 785003179) (.lf 714127441 877058669))) (.spC (.lf 956320618 1255869078) (.lf 956320618 1255869078))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_53 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 605789318 740593731) (.lf 665588264 828992173)) (.spT (.lf 619015619 755408322) (.lf 683051718 846126128))) (.spC (.lf 914264453 1214497056) (.lf 914264453 1214497056))) (.spT (.spC (.spT (.lf 633434831 770441458) (.lf 698962572 863272425)) (.spT (.lf 647177993 785003179) (.lf 714127441 877058669))) (.spC (.lf 956320618 1255869078) (.lf 956320618 1255869078)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B0d_sub_53_p0 c4_B0d_sub_53_p1)

private theorem c4_B0d_sub_54_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1142456658 1621425469) (.lf 1142456658 1621425469)) (.lf 1357277569 2065714170)) (.spT (.lf 1194800290 1678933439) (.lf 1419463593 2133366028))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_54_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1566504337 2559600290) (.lf 1667464076 2820141552)) (.spT (.lf 1635430527 2624904957) (.lf 1740832495 2893509971))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_54 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1142456658 1621425469) (.lf 1142456658 1621425469)) (.lf 1357277569 2065714170)) (.spT (.lf 1194800290 1678933439) (.lf 1419463593 2133366028))) (.spC (.spT (.lf 1566504337 2559600290) (.lf 1667464076 2820141552)) (.spT (.lf 1635430527 2624904957) (.lf 1740832495 2893509971)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0d_sub_54_p0 c4_B0d_sub_54_p1)

theorem c4_B0d_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 99977325 107574622) (.lf 99977325 107574622)) (.lf 139491671 139491671)) (.spT (.spC (.lf 99666732 107147111) (.lf 99666732 107147111)) (.lf 139720947 139720947))) (.spC (.spT (.spC (.lf 99812657 107233238) (.lf 99812657 107233238)) (.lf 140001304 140001304)) (.spT (.spC (.lf 100007794 107367507) (.lf 100007794 107367507)) (.lf 140322947 140322947)))) (.spC (.spC (.spT (.spC (.lf 100105773 107394863) (.spT (.lf 94515802 94515802) (.lf 100154725 107443814))) (.lf 140678168 140678168)) (.spT (.spC (.spT (.lf 94556608 94556608) (.lf 100203317 107479531)) (.spT (.lf 94604874 94604874) (.lf 100350531 107577674))) (.lf 141060836 141060836))) (.spC (.spT (.spC (.spT (.lf 94660004 94660004) (.lf 100447859 107603592)) (.spT (.lf 94721455 94721455) (.lf 100497074 107652807))) (.lf 141466032 141466032)) (.spT (.spC (.spT (.lf 94788736 94788736) (.lf 100673417 107775310)) (.spT (.lf 94861400 94861400) (.lf 100771635 107922637))) (.lf 141889768 141889768))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 94939039 94939039) (.lf 100867281 107955898)) (.spT (.lf 95021282 95021282) (.lf 100965785 108054401))) (.lf 142328794 142328794)) (.spT (.spC (.spT (.lf 95107790 95107790) (.lf 101113828 108147883)) (.spT (.lf 95198251 95198251) (.lf 101262017 108246675))) (.lf 142780438 142780438))) (.spC (.spT (.spC (.spT (.lf 95292380 95292380) (.lf 101360955 108380694)) (.spT (.lf 95389917 95389917) (.lf 101460037 108479776))) (.lf 143242493 143242493)) (.spT (.spC (.spT (.lf 95490621 95490621) (.lf 101608491 108613347)) (.spT (.lf 95594269 95594269) (.lf 101757623 108712768))) (.lf 143713124 143713124)))) (.spC (.spC (.spT (.spC (.spT (.lf 95700659 95700659) (.lf 101905533 108854878)) (.spT (.lf 95809601 95809601) (.lf 102055100 109004446))) (.lf 144190799 144190799)) (.spT (.spC (.spT (.lf 95920921 95920921) (.lf 102254695 109138974)) (.spT (.lf 96034458 96034458) (.lf 102354749 109239027))) (.lf 144674233 144674233))) (.spC (.spT (.spC (.spT (.lf 96150064 96150064) (.lf 102504341 109382497)) (.spT (.lf 96267600 96267600) (.lf 102654935 109533091))) (.lf 145162342 145162342)) (.spT (.spC (.spT (.lf 96386937 96386937) (.lf 102782326 109668846)) (.spT (.lf 96507957 96507957) (.lf 102982877 109769122))) (.lf 145654213 145654213)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 175415512 175415512) (.lf 184496982 202742681)) (.spT (.lf 175908942 175908942) (.lf 185306574 203462318))) (.spC (.lf 251606481 281209787) (.lf 251606481 281209787))) (.spT (.spC (.spT (.lf 176447081 176447081) (.lf 185854247 203912454)) (.spT (.lf 177020537 177020537) (.lf 186580240 204547698))) (.lf 253828717 283163345))) (.spC (.spT (.spC (.spT (.lf 177621980 177621980) (.lf 187311100 205215817)) (.spT (.lf 178245628 178245628) (.lf 188043499 205856666))) (.lf 256068468 285349107)) (.spT (.spC (.spT (.lf 178886880 178886880) (.lf 188964389 206691473)) (.spT (.lf 179542045 179542045) (.lf 189703976 207338611))) (.lf 273055733 273055733)))) (.spC (.spC (.spT (.spC (.spT (.lf 180208143 180208143) (.lf 190634676 208123124)) (.spT (.lf 180882753 180882753) (.lf 191287535 208869248))) (.lf 275522844 275522844)) (.spT (.spC (.spT (.lf 181563897 181563897) (.lf 192130219 209724357)) (.spT (.lf 182249952 182249952) (.lf 192882933 210477070))) (.lf 277980303 277980303))) (.spC (.spT (.spC (.spT (.lf 182939581 182939581) (.lf 193822227 211183234)) (.spT (.lf 183631681 183631681) (.lf 194581569 211942576))) (.lf 280419172 280419172)) (.spT (.spC (.spT (.lf 184325337 184325337) (.lf 195342589 212751660)) (.spT (.lf 185019789 185019789) (.lf 196204394 213517710))) (.lf 282834122 282834122))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 318209929 361044759) (.lf 349621210 400650287)) (.spT (.lf 320579124 364355729) (.lf 353742481 404428119))) (.spC (.lf 480306224 568096027) (.lf 480306224 568096027))) (.spT (.spC (.spT (.lf 324045226 367547457) (.lf 357567146 408053111)) (.spT (.lf 327865013 370578315) (.lf 361782083 412268048))) (.spC (.lf 491222274 579044254) (.lf 491222274 579044254)))) (.spC (.spT (.spC (.spT (.lf 331085660 373687358) (.lf 365335901 415786612)) (.spT (.lf 334503948 377565909) (.lf 369107805 419378902))) (.spC (.lf 502388419 590664615) (.lf 502388419 590664615))) (.spT (.spC (.spT (.lf 337947922 380772288) (.lf 372908051 423015778)) (.spT (.lf 341101659 384041214) (.lf 376388038 426678922))) (.lf 514034063 600976737)))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 605789318 740593731) (.lf 665588264 828992173)) (.spT (.lf 619015619 755408322) (.lf 683051718 846126128))) (.spC (.lf 914264453 1214497056) (.lf 914264453 1214497056))) (.spT (.spC (.spT (.lf 633434831 770441458) (.lf 698962572 863272425)) (.spT (.lf 647177993 785003179) (.lf 714127441 877058669))) (.spC (.lf 956320618 1255869078) (.lf 956320618 1255869078)))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1142456658 1621425469) (.lf 1142456658 1621425469)) (.lf 1357277569 2065714170)) (.spT (.lf 1194800290 1678933439) (.lf 1419463593 2133366028))) (.spC (.spT (.lf 1566504337 2559600290) (.lf 1667464076 2820141552)) (.spT (.lf 1635430527 2624904957) (.lf 1740832495 2893509971)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) :=
  ⟨c4_B0d_sub_50, c4_B0d_sub_51, c4_B0d_sub_52, c4_B0d_sub_53, c4_B0d_sub_54, c4_B0d_bot_s0_4⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:19:44.913344+00:00
-- url     : https://prove2.me/submissions/4d87fbf9-e1f0-46c4-b105-1e6f472d3b9c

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

private theorem c4_B2b_sub_76_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 221819631 262327642) (.spT (.lf 218967913 218967913) (.lf 220519906 260161434))) (.lf 303975050 363994972)) (.spT (.spC (.lf 216252729 253952507) (.spT (.lf 212727527 212727527) (.lf 214563254 252051849))) (.lf 295345162 351566586))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_76_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 210425514 248388210) (.spT (.lf 207993953 207993953) (.lf 209192552 247155248))) (.lf 289335082 343859045)) (.spT (.spC (.lf 205282118 243422366) (.spT (.lf 204388784 204388784) (.lf 204379999 242720718))) (.lf 282917814 337728304))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_76_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 202637850 240377926) (.spT (.lf 201651709 201651709) (.lf 202044185 238992706))) (.lf 277688906 333253607)) (.spT (.spC (.lf 201159461 236741728) (.spT (.lf 199597844 199597844) (.lf 200570127 235955948))) (.lf 305687553 305687553))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_76_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.lf 199352860 234159527) (.spT (.lf 198092334 198092334) (.lf 199547541 233380805))) (.lf 303425934 303425934)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_76_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197512741 197512741) (.lf 199304440 232411863)) (.spT (.lf 197034576 197034576) (.lf 199012205 231632569))) (.lf 301861439 301861439)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_76 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 221819631 262327642) (.spT (.lf 218967913 218967913) (.lf 220519906 260161434))) (.lf 303975050 363994972)) (.spT (.spC (.lf 216252729 253952507) (.spT (.lf 212727527 212727527) (.lf 214563254 252051849))) (.lf 295345162 351566586))) (.spC (.spT (.spC (.lf 210425514 248388210) (.spT (.lf 207993953 207993953) (.lf 209192552 247155248))) (.lf 289335082 343859045)) (.spT (.spC (.lf 205282118 243422366) (.spT (.lf 204388784 204388784) (.lf 204379999 242720718))) (.lf 282917814 337728304)))) (.spC (.spC (.spT (.spC (.lf 202637850 240377926) (.spT (.lf 201651709 201651709) (.lf 202044185 238992706))) (.lf 277688906 333253607)) (.spT (.spC (.lf 201159461 236741728) (.spT (.lf 199597844 199597844) (.lf 200570127 235955948))) (.lf 305687553 305687553))) (.spC (.spT (.spC (.lf 199352860 234159527) (.spT (.lf 198092334 198092334) (.lf 199547541 233380805))) (.lf 303425934 303425934)) (.spT (.spC (.spT (.lf 197512741 197512741) (.lf 199304440 232411863)) (.spT (.lf 197034576 197034576) (.lf 199012205 231632569))) (.lf 301861439 301861439))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B2b_sub_76_p0 c4_B2b_sub_76_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B2b_sub_76_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B2b_sub_76_p3 c4_B2b_sub_76_p4)))

private theorem c4_B2b_sub_77_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 383642051 466319874) (.lf 423329159 518409204)) (.spT (.lf 374454072 450929194) (.lf 412745930 501313218))) (.spC (.lf 571192849 715118565) (.lf 571192849 715118565))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_77_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 367571810 439604471) (.lf 405596480 487927489)) (.spT (.lf 358953100 431587388) (.lf 396941657 478879265))) (.spC (.lf 551111157 677124252) (.lf 551111157 677124252))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_77_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 352992144 426956051) (.lf 389508573 472601587)) (.spT (.lf 350077687 420716276) (.lf 386292620 467493898))) (.lf 533949029 659290536)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_77_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 347969589 416582203) (.lf 384795745 462427008)) (.spT (.lf 347121710 412943465) (.lf 383858133 458676562))) (.lf 527505866 645516640)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_77 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 383642051 466319874) (.lf 423329159 518409204)) (.spT (.lf 374454072 450929194) (.lf 412745930 501313218))) (.spC (.lf 571192849 715118565) (.lf 571192849 715118565))) (.spT (.spC (.spT (.lf 367571810 439604471) (.lf 405596480 487927489)) (.spT (.lf 358953100 431587388) (.lf 396941657 478879265))) (.spC (.lf 551111157 677124252) (.lf 551111157 677124252)))) (.spC (.spT (.spC (.spT (.lf 352992144 426956051) (.lf 389508573 472601587)) (.spT (.lf 350077687 420716276) (.lf 386292620 467493898))) (.lf 533949029 659290536)) (.spT (.spC (.spT (.lf 347969589 416582203) (.lf 384795745 462427008)) (.spT (.lf 347121710 412943465) (.lf 383858133 458676562))) (.lf 527505866 645516640)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B2b_sub_77_p0 c4_B2b_sub_77_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B2b_sub_77_p2 c4_B2b_sub_77_p3))

private theorem c4_B2b_sub_78_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 720671101 926102209) (.lf 791810308 1031264515)) (.spT (.lf 695614754 874695804) (.lf 765924202 974924167))) (.spC (.lf 1051425741 1422811081) (.lf 1051425741 1422811081))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_78_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 678834865 849126804) (.lf 749867208 943592497)) (.spT (.lf 665191698 830949058) (.lf 734004633 925566843))) (.spC (.lf 1014134170 1315376003) (.lf 1014134170 1315376003))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_78 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 720671101 926102209) (.lf 791810308 1031264515)) (.spT (.lf 695614754 874695804) (.lf 765924202 974924167))) (.spC (.lf 1051425741 1422811081) (.lf 1051425741 1422811081))) (.spT (.spC (.spT (.lf 678834865 849126804) (.lf 749867208 943592497)) (.spT (.lf 665191698 830949058) (.lf 734004633 925566843))) (.spC (.lf 1014134170 1315376003) (.lf 1014134170 1315376003)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B2b_sub_78_p0 c4_B2b_sub_78_p1)

private theorem c4_B2b_sub_79_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1303429069 1849940260) (.lf 1303429069 1849940260)) (.spC (.lf 1537377877 2289986826) (.lf 1537377877 2289986826))) (.spT (.lf 1266117168 1701075343) (.lf 1385153825 1895862600))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_79_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1760366349 2743572220) (.spC (.lf 1968111446 3210087526) (.lf 1968111446 3210087526))) (.spT (.lf 1714839633 2486564989) (.lf 1817801019 2681836583))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_79 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1303429069 1849940260) (.lf 1303429069 1849940260)) (.spC (.lf 1537377877 2289986826) (.lf 1537377877 2289986826))) (.spT (.lf 1266117168 1701075343) (.lf 1385153825 1895862600))) (.spC (.spT (.lf 1760366349 2743572220) (.spC (.lf 1968111446 3210087526) (.lf 1968111446 3210087526))) (.spT (.lf 1714839633 2486564989) (.lf 1817801019 2681836583)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B2b_sub_79_p0 c4_B2b_sub_79_p1)

theorem c4_B2b_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2b_sub_81_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17337928 17337928) (.lf 18493176 20987655)) (.spT (.lf 17297496 17297496) (.lf 18447871 20951412))) (.lf 28016830 31903303)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17257380 17257380) (.lf 18419359 20892192)) (.spT (.lf 17217578 17217578) (.lf 18365658 20838491))) (.lf 27948496 31799116)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17178085 17178085) (.lf 18356520 20802378)) (.spT (.lf 17138899 17138899) (.lf 18303003 20766700))) (.lf 28034013 31689932)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17100015 17100015) (.lf 18276157 20707559)) (.spT (.lf 17061431 17061431) (.lf 18258361 20671968))) (.lf 27965637 31766778)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p4 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17023144 17023144) (.lf 18213805 20633666)) (.spT (.lf 16985149 16985149) (.lf 18178335 20580461))) (.lf 27870228 31657613)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p5 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16947445 16947445) (.lf 18151689 20550678)) (.spT (.lf 16910028 16910028) (.lf 18116306 20497603))) (.lf 27802252 31565428)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p6 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16872894 16872894) (.lf 18089764 20467876)) (.spT (.lf 16836041 16836041) (.lf 18054467 20414930))) (.lf 27734434 31473407)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p7 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16799466 16799466) (.lf 18019273 20383384)) (.spT (.lf 16763166 16763166) (.lf 17992877 20339391))) (.lf 27653340 31356735)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p8 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16727138 16727138) (.lf 17958194 20295994)) (.spT (.lf 16691379 16691379) (.lf 17931875 20252129))) (.lf 27573067 31263810)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p9 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16655886 16655886) (.lf 17905642 20222792)) (.spT (.lf 16620657 16620657) (.lf 17870635 20179034))) (.lf 27505816 31172609)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p10 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16585689 16585689) (.lf 17835749 20134885)) (.spT (.lf 16550979 16550979) (.lf 17800845 20099982))) (.lf 27425259 31078811)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p11 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16516525 16516525) (.lf 17774838 20051113)) (.spT (.lf 16482323 16482323) (.lf 17740019 20016294))) (.lf 27358368 30977051)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p12 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16448372 16448372) (.lf 17722875 19979060)) (.spT (.lf 16414669 16414669) (.lf 17688159 19944343))) (.lf 27278389 30873057)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p13 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16381211 16381211) (.lf 17661064 19906415)) (.spT (.lf 16347995 16347995) (.lf 17635206 19871938))) (.lf 27225163 30796480)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p14 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16315020 16315020) (.lf 17584769 19822087)) (.spT (.lf 16282283 16282283) (.lf 17584769 19787539))) (.lf 27233149 30714868)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_81_p15 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16249782 16249782) (.lf 17549348 19762592)) (.spT (.lf 16217513 16217513) (.lf 17515038 19728283))) (.lf 27180011 30704189)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_81 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17337928 17337928) (.lf 18493176 20987655)) (.spT (.lf 17297496 17297496) (.lf 18447871 20951412))) (.lf 28016830 31903303)) (.spT (.spC (.spT (.lf 17257380 17257380) (.lf 18419359 20892192)) (.spT (.lf 17217578 17217578) (.lf 18365658 20838491))) (.lf 27948496 31799116))) (.spC (.spT (.spC (.spT (.lf 17178085 17178085) (.lf 18356520 20802378)) (.spT (.lf 17138899 17138899) (.lf 18303003 20766700))) (.lf 28034013 31689932)) (.spT (.spC (.spT (.lf 17100015 17100015) (.lf 18276157 20707559)) (.spT (.lf 17061431 17061431) (.lf 18258361 20671968))) (.lf 27965637 31766778)))) (.spC (.spC (.spT (.spC (.spT (.lf 17023144 17023144) (.lf 18213805 20633666)) (.spT (.lf 16985149 16985149) (.lf 18178335 20580461))) (.lf 27870228 31657613)) (.spT (.spC (.spT (.lf 16947445 16947445) (.lf 18151689 20550678)) (.spT (.lf 16910028 16910028) (.lf 18116306 20497603))) (.lf 27802252 31565428))) (.spC (.spT (.spC (.spT (.lf 16872894 16872894) (.lf 18089764 20467876)) (.spT (.lf 16836041 16836041) (.lf 18054467 20414930))) (.lf 27734434 31473407)) (.spT (.spC (.spT (.lf 16799466 16799466) (.lf 18019273 20383384)) (.spT (.lf 16763166 16763166) (.lf 17992877 20339391))) (.lf 27653340 31356735))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16727138 16727138) (.lf 17958194 20295994)) (.spT (.lf 16691379 16691379) (.lf 17931875 20252129))) (.lf 27573067 31263810)) (.spT (.spC (.spT (.lf 16655886 16655886) (.lf 17905642 20222792)) (.spT (.lf 16620657 16620657) (.lf 17870635 20179034))) (.lf 27505816 31172609))) (.spC (.spT (.spC (.spT (.lf 16585689 16585689) (.lf 17835749 20134885)) (.spT (.lf 16550979 16550979) (.lf 17800845 20099982))) (.lf 27425259 31078811)) (.spT (.spC (.spT (.lf 16516525 16516525) (.lf 17774838 20051113)) (.spT (.lf 16482323 16482323) (.lf 17740019 20016294))) (.lf 27358368 30977051)))) (.spC (.spC (.spT (.spC (.spT (.lf 16448372 16448372) (.lf 17722875 19979060)) (.spT (.lf 16414669 16414669) (.lf 17688159 19944343))) (.lf 27278389 30873057)) (.spT (.spC (.spT (.lf 16381211 16381211) (.lf 17661064 19906415)) (.spT (.lf 16347995 16347995) (.lf 17635206 19871938))) (.lf 27225163 30796480))) (.spC (.spT (.spC (.spT (.lf 16315020 16315020) (.lf 17584769 19822087)) (.spT (.lf 16282283 16282283) (.lf 17584769 19787539))) (.lf 27233149 30714868)) (.spT (.spC (.spT (.lf 16249782 16249782) (.lf 17549348 19762592)) (.spT (.lf 16217513 16217513) (.lf 17515038 19728283))) (.lf 27180011 30704189)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B2b_sub_81_p0 c4_B2b_sub_81_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B2b_sub_81_p2 c4_B2b_sub_81_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B2b_sub_81_p4 c4_B2b_sub_81_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B2b_sub_81_p6 c4_B2b_sub_81_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B2b_sub_81_p8 c4_B2b_sub_81_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B2b_sub_81_p10 c4_B2b_sub_81_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B2b_sub_81_p12 c4_B2b_sub_81_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B2b_sub_81_p14 c4_B2b_sub_81_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 221819631 262327642) (.spT (.lf 218967913 218967913) (.lf 220519906 260161434))) (.lf 303975050 363994972)) (.spT (.spC (.lf 216252729 253952507) (.spT (.lf 212727527 212727527) (.lf 214563254 252051849))) (.lf 295345162 351566586))) (.spC (.spT (.spC (.lf 210425514 248388210) (.spT (.lf 207993953 207993953) (.lf 209192552 247155248))) (.lf 289335082 343859045)) (.spT (.spC (.lf 205282118 243422366) (.spT (.lf 204388784 204388784) (.lf 204379999 242720718))) (.lf 282917814 337728304)))) (.spC (.spC (.spT (.spC (.lf 202637850 240377926) (.spT (.lf 201651709 201651709) (.lf 202044185 238992706))) (.lf 277688906 333253607)) (.spT (.spC (.lf 201159461 236741728) (.spT (.lf 199597844 199597844) (.lf 200570127 235955948))) (.lf 305687553 305687553))) (.spC (.spT (.spC (.lf 199352860 234159527) (.spT (.lf 198092334 198092334) (.lf 199547541 233380805))) (.lf 303425934 303425934)) (.spT (.spC (.spT (.lf 197512741 197512741) (.lf 199304440 232411863)) (.spT (.lf 197034576 197034576) (.lf 199012205 231632569))) (.lf 301861439 301861439))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 383642051 466319874) (.lf 423329159 518409204)) (.spT (.lf 374454072 450929194) (.lf 412745930 501313218))) (.spC (.lf 571192849 715118565) (.lf 571192849 715118565))) (.spT (.spC (.spT (.lf 367571810 439604471) (.lf 405596480 487927489)) (.spT (.lf 358953100 431587388) (.lf 396941657 478879265))) (.spC (.lf 551111157 677124252) (.lf 551111157 677124252)))) (.spC (.spT (.spC (.spT (.lf 352992144 426956051) (.lf 389508573 472601587)) (.spT (.lf 350077687 420716276) (.lf 386292620 467493898))) (.lf 533949029 659290536)) (.spT (.spC (.spT (.lf 347969589 416582203) (.lf 384795745 462427008)) (.spT (.lf 347121710 412943465) (.lf 383858133 458676562))) (.lf 527505866 645516640)))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 720671101 926102209) (.lf 791810308 1031264515)) (.spT (.lf 695614754 874695804) (.lf 765924202 974924167))) (.spC (.lf 1051425741 1422811081) (.lf 1051425741 1422811081))) (.spT (.spC (.spT (.lf 678834865 849126804) (.lf 749867208 943592497)) (.spT (.lf 665191698 830949058) (.lf 734004633 925566843))) (.spC (.lf 1014134170 1315376003) (.lf 1014134170 1315376003)))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1303429069 1849940260) (.lf 1303429069 1849940260)) (.spC (.lf 1537377877 2289986826) (.lf 1537377877 2289986826))) (.spT (.lf 1266117168 1701075343) (.lf 1385153825 1895862600))) (.spC (.spT (.lf 1760366349 2743572220) (.spC (.lf 1968111446 3210087526) (.lf 1968111446 3210087526))) (.spT (.lf 1714839633 2486564989) (.lf 1817801019 2681836583)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17337928 17337928) (.lf 18493176 20987655)) (.spT (.lf 17297496 17297496) (.lf 18447871 20951412))) (.lf 28016830 31903303)) (.spT (.spC (.spT (.lf 17257380 17257380) (.lf 18419359 20892192)) (.spT (.lf 17217578 17217578) (.lf 18365658 20838491))) (.lf 27948496 31799116))) (.spC (.spT (.spC (.spT (.lf 17178085 17178085) (.lf 18356520 20802378)) (.spT (.lf 17138899 17138899) (.lf 18303003 20766700))) (.lf 28034013 31689932)) (.spT (.spC (.spT (.lf 17100015 17100015) (.lf 18276157 20707559)) (.spT (.lf 17061431 17061431) (.lf 18258361 20671968))) (.lf 27965637 31766778)))) (.spC (.spC (.spT (.spC (.spT (.lf 17023144 17023144) (.lf 18213805 20633666)) (.spT (.lf 16985149 16985149) (.lf 18178335 20580461))) (.lf 27870228 31657613)) (.spT (.spC (.spT (.lf 16947445 16947445) (.lf 18151689 20550678)) (.spT (.lf 16910028 16910028) (.lf 18116306 20497603))) (.lf 27802252 31565428))) (.spC (.spT (.spC (.spT (.lf 16872894 16872894) (.lf 18089764 20467876)) (.spT (.lf 16836041 16836041) (.lf 18054467 20414930))) (.lf 27734434 31473407)) (.spT (.spC (.spT (.lf 16799466 16799466) (.lf 18019273 20383384)) (.spT (.lf 16763166 16763166) (.lf 17992877 20339391))) (.lf 27653340 31356735))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16727138 16727138) (.lf 17958194 20295994)) (.spT (.lf 16691379 16691379) (.lf 17931875 20252129))) (.lf 27573067 31263810)) (.spT (.spC (.spT (.lf 16655886 16655886) (.lf 17905642 20222792)) (.spT (.lf 16620657 16620657) (.lf 17870635 20179034))) (.lf 27505816 31172609))) (.spC (.spT (.spC (.spT (.lf 16585689 16585689) (.lf 17835749 20134885)) (.spT (.lf 16550979 16550979) (.lf 17800845 20099982))) (.lf 27425259 31078811)) (.spT (.spC (.spT (.lf 16516525 16516525) (.lf 17774838 20051113)) (.spT (.lf 16482323 16482323) (.lf 17740019 20016294))) (.lf 27358368 30977051)))) (.spC (.spC (.spT (.spC (.spT (.lf 16448372 16448372) (.lf 17722875 19979060)) (.spT (.lf 16414669 16414669) (.lf 17688159 19944343))) (.lf 27278389 30873057)) (.spT (.spC (.spT (.lf 16381211 16381211) (.lf 17661064 19906415)) (.spT (.lf 16347995 16347995) (.lf 17635206 19871938))) (.lf 27225163 30796480))) (.spC (.spT (.spC (.spT (.lf 16315020 16315020) (.lf 17584769 19822087)) (.spT (.lf 16282283 16282283) (.lf 17584769 19787539))) (.lf 27233149 30714868)) (.spT (.spC (.spT (.lf 16249782 16249782) (.lf 17549348 19762592)) (.spT (.lf 16217513 16217513) (.lf 17515038 19728283))) (.lf 27180011 30704189)))))) = true) :=
  ⟨c4_B2b_sub_76, c4_B2b_sub_77, c4_B2b_sub_78, c4_B2b_sub_79, c4_B2b_bot_s1_1, c4_B2b_sub_81⟩

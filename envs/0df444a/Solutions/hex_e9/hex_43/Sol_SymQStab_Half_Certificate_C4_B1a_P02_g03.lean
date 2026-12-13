-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:40.365967+00:00
-- url     : https://prove2.me/submissions/bd5a5c01-b0e0-4ee7-8387-84b4b62302d8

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_47_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 176373837 176373837) (.lf 183558108 205807264)) (.spT (.lf 176869963 176869963) (.lf 184277591 206346876))) (.lf 250393357 285464313)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_47_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 177411041 177411041) (.lf 184956915 206920939)) (.spT (.lf 177987631 177987631) (.lf 185770111 207643780))) (.lf 252726596 287541125)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_47_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 178592359 178592359) (.lf 186500300 208287035)) (.spT (.lf 179219414 179219414) (.lf 187229529 208925110))) (.lf 272071981 272071981)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_47_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 179864170 179864170) (.lf 188146433 209657562)) (.spT (.lf 180522914 180522914) (.lf 188882818 210393948))) (.lf 274547483 274547483)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_47_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 181192651 181192651) (.lf 189798721 211166669)) (.spT (.lf 181870947 181870947) (.lf 190540847 211908795))) (.lf 277028073 277028073)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_47_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 182555812 182555812) (.lf 191288440 212562077)) (.spT (.lf 183245615 183245615) (.lf 192131533 213405170))) (.lf 279498957 279498957)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_47_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 183939012 183939012) (.lf 193074351 214183061)) (.spT (.lf 184634893 184634893) (.lf 193830764 214939473))) (.lf 281951151 281951151)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_47_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 185332338 185332338) (.lf 194682609 215622049)) (.spT (.lf 186030584 186030584) (.lf 195446070 216480943))) (.lf 284379294 284379294)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_47 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 176373837 176373837) (.lf 183558108 205807264)) (.spT (.lf 176869963 176869963) (.lf 184277591 206346876))) (.lf 250393357 285464313)) (.spT (.spC (.spT (.lf 177411041 177411041) (.lf 184956915 206920939)) (.spT (.lf 177987631 177987631) (.lf 185770111 207643780))) (.lf 252726596 287541125))) (.spC (.spT (.spC (.spT (.lf 178592359 178592359) (.lf 186500300 208287035)) (.spT (.lf 179219414 179219414) (.lf 187229529 208925110))) (.lf 272071981 272071981)) (.spT (.spC (.spT (.lf 179864170 179864170) (.lf 188146433 209657562)) (.spT (.lf 180522914 180522914) (.lf 188882818 210393948))) (.lf 274547483 274547483)))) (.spC (.spC (.spT (.spC (.spT (.lf 181192651 181192651) (.lf 189798721 211166669)) (.spT (.lf 181870947 181870947) (.lf 190540847 211908795))) (.lf 277028073 277028073)) (.spT (.spC (.spT (.lf 182555812 182555812) (.lf 191288440 212562077)) (.spT (.lf 183245615 183245615) (.lf 192131533 213405170))) (.lf 279498957 279498957))) (.spC (.spT (.spC (.spT (.lf 183939012 183939012) (.lf 193074351 214183061)) (.spT (.lf 184634893 184634893) (.lf 193830764 214939473))) (.lf 281951151 281951151)) (.spT (.spC (.spT (.lf 185332338 185332338) (.lf 194682609 215622049)) (.spT (.lf 186030584 186030584) (.lf 195446070 216480943))) (.lf 284379294 284379294))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B1a_sub_47_p0 c4_B1a_sub_47_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B1a_sub_47_p2 c4_B1a_sub_47_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B1a_sub_47_p4 c4_B1a_sub_47_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B1a_sub_47_p6 c4_B1a_sub_47_p7)))

private theorem c4_B1a_sub_48_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 315867292 366074543) (.lf 348543219 406919451)) (.spT (.lf 319651453 369432902) (.lf 351960309 410678251))) (.spC (.lf 477886418 576634940) (.lf 477886418 576634940))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_48_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 322690905 372283779) (.lf 356456836 414404167)) (.spT (.lf 326206057 375717024) (.lf 359951511 417898842))) (.spC (.lf 490393486 588801386) (.lf 490393486 588801386))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_48_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 329750629 379057923) (.lf 363862763 421698090)) (.spT (.lf 333155134 382195490) (.lf 367619458 425275895))) (.lf 500362647 599263225)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_48_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 336585220 385340700) (.lf 371404381 428864651)) (.spT (.lf 339891558 388561530) (.lf 375052754 432513024))) (.lf 511096533 609567219)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_48 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 315867292 366074543) (.lf 348543219 406919451)) (.spT (.lf 319651453 369432902) (.lf 351960309 410678251))) (.spC (.lf 477886418 576634940) (.lf 477886418 576634940))) (.spT (.spC (.spT (.lf 322690905 372283779) (.lf 356456836 414404167)) (.spT (.lf 326206057 375717024) (.lf 359951511 417898842))) (.spC (.lf 490393486 588801386) (.lf 490393486 588801386)))) (.spC (.spT (.spC (.spT (.lf 329750629 379057923) (.lf 363862763 421698090)) (.spT (.lf 333155134 382195490) (.lf 367619458 425275895))) (.lf 500362647 599263225)) (.spT (.spC (.spT (.lf 336585220 385340700) (.lf 371404381 428864651)) (.spT (.lf 339891558 388561530) (.lf 375052754 432513024))) (.lf 511096533 609567219)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B1a_sub_48_p0 c4_B1a_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B1a_sub_48_p2 c4_B1a_sub_48_p3))

private theorem c4_B1a_sub_49_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 603191854 751409736) (.lf 662734397 842017954)) (.spT (.lf 618781305 767534448) (.lf 679862722 857828715))) (.spC (.lf 909771494 1231859584) (.lf 909771494 1231859584))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_49_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 632422680 782491462) (.lf 694850670 874776316)) (.spT (.lf 644642216 795408338) (.lf 711329342 889881766))) (.spC (.lf 952573556 1275061232) (.lf 952573556 1275061232))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_49 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 603191854 751409736) (.lf 662734397 842017954)) (.spT (.lf 618781305 767534448) (.lf 679862722 857828715))) (.spC (.lf 909771494 1231859584) (.lf 909771494 1231859584))) (.spT (.spC (.spT (.lf 632422680 782491462) (.lf 694850670 874776316)) (.spT (.lf 644642216 795408338) (.lf 711329342 889881766))) (.spC (.lf 952573556 1275061232) (.lf 952573556 1275061232)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B1a_sub_49_p0 c4_B1a_sub_49_p1)

theorem c4_B1a_sub_50 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1137088187 1644616979) (.lf 1137088187 1644616979)) (.lf 1243993914 1863287784)) (.spT (.lf 1191450969 1698728081) (.lf 1303467727 1922761597))) (.spC (.spT (.lf 1562384702 2590968836) (.lf 1659628563 2856768723)) (.lf 1699459649 2903238323))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1a_sub_52_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16666214 16666214) (.lf 18522388 19745038)) (.spT (.lf 16621445 16621445) (.lf 18486247 19699861))) (.spT (.lf 16554931 16554931) (.lf 18414316 19618930))) (.spC (.lf 28057073 29969285) (.lf 28057073 29969285))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_52_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16467419 16467419) (.lf 18341308 19542246)) (.spT (.lf 16381220 16381220) (.lf 18252272 19453210))) (.spC (.lf 27893315 29780796) (.lf 27852456 29726317))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_52_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16296306 16296306) (.lf 18180938 19366409)) (.spT (.lf 16212648 16212648) (.lf 18101352 19286823))) (.spC (.lf 27779303 29650752) (.spT (.lf 26177264 26177264) (.lf 27711449 29596469)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_52_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16130218 16130218) (.lf 21118753 21118753)) (.spT (.lf 16048990 16048990) (.lf 21043731 21043731))) (.spC (.spT (.lf 26107288 26107288) (.lf 27657483 29518060)) (.spT (.lf 26038471 26038471) (.lf 27603517 29437112)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_52_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15968938 15968938) (.lf 20969863 20969863)) (.spT (.lf 15890036 15890036) (.lf 20897125 20897125))) (.spC (.spT (.lf 25970788 25970788) (.lf 27536256 29381178)) (.spT (.lf 25904214 25904214) (.lf 27469258 29314180)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_52_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15812260 15812260) (.lf 20825493 20825493)) (.spT (.lf 15735587 15735587) (.lf 20754944 20754944))) (.spC (.spT (.lf 25838726 25838726) (.lf 27423570 29247035)) (.spT (.lf 25774300 25774300) (.lf 27370061 29193526)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_52_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15659992 15659992) (.lf 20685453 20685453)) (.spT (.lf 15103157 16050311) (.lf 20616999 20616999))) (.spC (.spT (.lf 25710914 25710914) (.lf 27303744 29114177)) (.spT (.lf 25648545 25648545) (.lf 27250547 29047680)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_52_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15035383 15982676) (.lf 20549561 20549561)) (.spT (.lf 14950115 15923460) (.lf 20483117 20483117))) (.spC (.spT (.lf 25587171 25587171) (.lf 27191619 28989248)) (.spT (.lf 25526774 25526774) (.lf 27138537 28922895)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_52 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16666214 16666214) (.lf 18522388 19745038)) (.spT (.lf 16621445 16621445) (.lf 18486247 19699861))) (.spT (.lf 16554931 16554931) (.lf 18414316 19618930))) (.spC (.lf 28057073 29969285) (.lf 28057073 29969285))) (.spT (.spC (.spT (.lf 16467419 16467419) (.lf 18341308 19542246)) (.spT (.lf 16381220 16381220) (.lf 18252272 19453210))) (.spC (.lf 27893315 29780796) (.lf 27852456 29726317)))) (.spC (.spT (.spC (.spT (.lf 16296306 16296306) (.lf 18180938 19366409)) (.spT (.lf 16212648 16212648) (.lf 18101352 19286823))) (.spC (.lf 27779303 29650752) (.spT (.lf 26177264 26177264) (.lf 27711449 29596469)))) (.spT (.spC (.spT (.lf 16130218 16130218) (.lf 21118753 21118753)) (.spT (.lf 16048990 16048990) (.lf 21043731 21043731))) (.spC (.spT (.lf 26107288 26107288) (.lf 27657483 29518060)) (.spT (.lf 26038471 26038471) (.lf 27603517 29437112)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15968938 15968938) (.lf 20969863 20969863)) (.spT (.lf 15890036 15890036) (.lf 20897125 20897125))) (.spC (.spT (.lf 25970788 25970788) (.lf 27536256 29381178)) (.spT (.lf 25904214 25904214) (.lf 27469258 29314180)))) (.spT (.spC (.spT (.lf 15812260 15812260) (.lf 20825493 20825493)) (.spT (.lf 15735587 15735587) (.lf 20754944 20754944))) (.spC (.spT (.lf 25838726 25838726) (.lf 27423570 29247035)) (.spT (.lf 25774300 25774300) (.lf 27370061 29193526))))) (.spC (.spT (.spC (.spT (.lf 15659992 15659992) (.lf 20685453 20685453)) (.spT (.lf 15103157 16050311) (.lf 20616999 20616999))) (.spC (.spT (.lf 25710914 25710914) (.lf 27303744 29114177)) (.spT (.lf 25648545 25648545) (.lf 27250547 29047680)))) (.spT (.spC (.spT (.lf 15035383 15982676) (.lf 20549561 20549561)) (.spT (.lf 14950115 15923460) (.lf 20483117 20483117))) (.spC (.spT (.lf 25587171 25587171) (.lf 27191619 28989248)) (.spT (.lf 25526774 25526774) (.lf 27138537 28922895))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩) (by decide +kernel) c4_B1a_sub_52_p0 c4_B1a_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩) (by decide +kernel) c4_B1a_sub_52_p2 c4_B1a_sub_52_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩) (by decide +kernel) c4_B1a_sub_52_p4 c4_B1a_sub_52_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) c4_B1a_sub_52_p6 c4_B1a_sub_52_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 176373837 176373837) (.lf 183558108 205807264)) (.spT (.lf 176869963 176869963) (.lf 184277591 206346876))) (.lf 250393357 285464313)) (.spT (.spC (.spT (.lf 177411041 177411041) (.lf 184956915 206920939)) (.spT (.lf 177987631 177987631) (.lf 185770111 207643780))) (.lf 252726596 287541125))) (.spC (.spT (.spC (.spT (.lf 178592359 178592359) (.lf 186500300 208287035)) (.spT (.lf 179219414 179219414) (.lf 187229529 208925110))) (.lf 272071981 272071981)) (.spT (.spC (.spT (.lf 179864170 179864170) (.lf 188146433 209657562)) (.spT (.lf 180522914 180522914) (.lf 188882818 210393948))) (.lf 274547483 274547483)))) (.spC (.spC (.spT (.spC (.spT (.lf 181192651 181192651) (.lf 189798721 211166669)) (.spT (.lf 181870947 181870947) (.lf 190540847 211908795))) (.lf 277028073 277028073)) (.spT (.spC (.spT (.lf 182555812 182555812) (.lf 191288440 212562077)) (.spT (.lf 183245615 183245615) (.lf 192131533 213405170))) (.lf 279498957 279498957))) (.spC (.spT (.spC (.spT (.lf 183939012 183939012) (.lf 193074351 214183061)) (.spT (.lf 184634893 184634893) (.lf 193830764 214939473))) (.lf 281951151 281951151)) (.spT (.spC (.spT (.lf 185332338 185332338) (.lf 194682609 215622049)) (.spT (.lf 186030584 186030584) (.lf 195446070 216480943))) (.lf 284379294 284379294))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 315867292 366074543) (.lf 348543219 406919451)) (.spT (.lf 319651453 369432902) (.lf 351960309 410678251))) (.spC (.lf 477886418 576634940) (.lf 477886418 576634940))) (.spT (.spC (.spT (.lf 322690905 372283779) (.lf 356456836 414404167)) (.spT (.lf 326206057 375717024) (.lf 359951511 417898842))) (.spC (.lf 490393486 588801386) (.lf 490393486 588801386)))) (.spC (.spT (.spC (.spT (.lf 329750629 379057923) (.lf 363862763 421698090)) (.spT (.lf 333155134 382195490) (.lf 367619458 425275895))) (.lf 500362647 599263225)) (.spT (.spC (.spT (.lf 336585220 385340700) (.lf 371404381 428864651)) (.spT (.lf 339891558 388561530) (.lf 375052754 432513024))) (.lf 511096533 609567219)))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 603191854 751409736) (.lf 662734397 842017954)) (.spT (.lf 618781305 767534448) (.lf 679862722 857828715))) (.spC (.lf 909771494 1231859584) (.lf 909771494 1231859584))) (.spT (.spC (.spT (.lf 632422680 782491462) (.lf 694850670 874776316)) (.spT (.lf 644642216 795408338) (.lf 711329342 889881766))) (.spC (.lf 952573556 1275061232) (.lf 952573556 1275061232)))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1137088187 1644616979) (.lf 1137088187 1644616979)) (.lf 1243993914 1863287784)) (.spT (.lf 1191450969 1698728081) (.lf 1303467727 1922761597))) (.spC (.spT (.lf 1562384702 2590968836) (.lf 1659628563 2856768723)) (.lf 1699459649 2903238323))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16666214 16666214) (.lf 18522388 19745038)) (.spT (.lf 16621445 16621445) (.lf 18486247 19699861))) (.spT (.lf 16554931 16554931) (.lf 18414316 19618930))) (.spC (.lf 28057073 29969285) (.lf 28057073 29969285))) (.spT (.spC (.spT (.lf 16467419 16467419) (.lf 18341308 19542246)) (.spT (.lf 16381220 16381220) (.lf 18252272 19453210))) (.spC (.lf 27893315 29780796) (.lf 27852456 29726317)))) (.spC (.spT (.spC (.spT (.lf 16296306 16296306) (.lf 18180938 19366409)) (.spT (.lf 16212648 16212648) (.lf 18101352 19286823))) (.spC (.lf 27779303 29650752) (.spT (.lf 26177264 26177264) (.lf 27711449 29596469)))) (.spT (.spC (.spT (.lf 16130218 16130218) (.lf 21118753 21118753)) (.spT (.lf 16048990 16048990) (.lf 21043731 21043731))) (.spC (.spT (.lf 26107288 26107288) (.lf 27657483 29518060)) (.spT (.lf 26038471 26038471) (.lf 27603517 29437112)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15968938 15968938) (.lf 20969863 20969863)) (.spT (.lf 15890036 15890036) (.lf 20897125 20897125))) (.spC (.spT (.lf 25970788 25970788) (.lf 27536256 29381178)) (.spT (.lf 25904214 25904214) (.lf 27469258 29314180)))) (.spT (.spC (.spT (.lf 15812260 15812260) (.lf 20825493 20825493)) (.spT (.lf 15735587 15735587) (.lf 20754944 20754944))) (.spC (.spT (.lf 25838726 25838726) (.lf 27423570 29247035)) (.spT (.lf 25774300 25774300) (.lf 27370061 29193526))))) (.spC (.spT (.spC (.spT (.lf 15659992 15659992) (.lf 20685453 20685453)) (.spT (.lf 15103157 16050311) (.lf 20616999 20616999))) (.spC (.spT (.lf 25710914 25710914) (.lf 27303744 29114177)) (.spT (.lf 25648545 25648545) (.lf 27250547 29047680)))) (.spT (.spC (.spT (.lf 15035383 15982676) (.lf 20549561 20549561)) (.spT (.lf 14950115 15923460) (.lf 20483117 20483117))) (.spC (.spT (.lf 25587171 25587171) (.lf 27191619 28989248)) (.spT (.lf 25526774 25526774) (.lf 27138537 28922895))))))) = true) :=
  ⟨c4_B1a_sub_47, c4_B1a_sub_48, c4_B1a_sub_49, c4_B1a_sub_50, c4_B1a_bot_s0_4, c4_B1a_sub_52⟩

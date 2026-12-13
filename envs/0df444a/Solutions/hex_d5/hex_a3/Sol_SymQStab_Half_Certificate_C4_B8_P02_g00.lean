-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:14:39.200474+00:00
-- url     : https://prove2.me/submissions/85d6dc9a-fc70-4dba-b253-32da5aa27fa0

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_53_p0 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 107302499 167410749) (.lf 126006604 197435760)) (.spT (.lf 104947316 163299432) (.lf 123808815 193284380))) (.spC (.spT (.lf 102313243 160234320) (.lf 120701338 189466676)) (.spT (.lf 100140568 158058915) (.lf 118138182 186670506)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_53_p1 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 98678421 155179517) (.lf 115879247 183244022)) (.spT (.lf 98005832 152549984) (.lf 115089418 180423203))) (.spC (.spT (.lf 96542122 150255957) (.lf 114420293 177967122)) (.spT (.lf 96165740 148578790) (.lf 113974210 175736707)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_53_p2 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 96531794 147084740) (.lf 113358437 173653123)) (.spT (.lf 95807752 145282410) (.lf 113026656 171773032))) (.spC (.spT (.lf 95527885 143706811) (.lf 112696491 170120051)) (.spT (.lf 95341307 142327682) (.lf 112476380 168689334)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_53_p3 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94903751 141353581) (.lf 112478519 167276365)) (.spT (.lf 95157266 140198202) (.lf 112259263 166070454))) (.spC (.spT (.lf 94718753 139101921) (.lf 112259263 164974173)) (.spT (.lf 94811252 138528942) (.lf 112368891 163987519)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_53 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 107302499 167410749) (.lf 126006604 197435760)) (.spT (.lf 104947316 163299432) (.lf 123808815 193284380))) (.spC (.spT (.lf 102313243 160234320) (.lf 120701338 189466676)) (.spT (.lf 100140568 158058915) (.lf 118138182 186670506)))) (.spC (.spC (.spT (.lf 98678421 155179517) (.lf 115879247 183244022)) (.spT (.lf 98005832 152549984) (.lf 115089418 180423203))) (.spC (.spT (.lf 96542122 150255957) (.lf 114420293 177967122)) (.spT (.lf 96165740 148578790) (.lf 113974210 175736707))))) (.spC (.spC (.spC (.spT (.lf 96531794 147084740) (.lf 113358437 173653123)) (.spT (.lf 95807752 145282410) (.lf 113026656 171773032))) (.spC (.spT (.lf 95527885 143706811) (.lf 112696491 170120051)) (.spT (.lf 95341307 142327682) (.lf 112476380 168689334)))) (.spC (.spC (.spT (.lf 94903751 141353581) (.lf 112478519 167276365)) (.spT (.lf 95157266 140198202) (.lf 112259263 166070454))) (.spC (.spT (.lf 94718753 139101921) (.lf 112259263 164974173)) (.spT (.lf 94811252 138528942) (.lf 112368891 163987519)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B8_sub_53_p0 c4_B8_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B8_sub_53_p2 c4_B8_sub_53_p3))

private theorem c4_B8_sub_54_p0 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 199727620 313900284) (.lf 236714216 373541171)) (.spT (.lf 191369287 302312717) (.lf 227862965 361058638))) (.spC (.spT (.lf 185418687 293604183) (.lf 219755481 349401474)) (.spT (.lf 183193463 285610044) (.lf 217621933 340440570)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_54_p1 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 182045250 279438556) (.lf 216257931 333080660)) (.spT (.lf 181091292 274109166) (.lf 215624981 327173126))) (.spC (.spT (.lf 180915136 270164439) (.lf 215415231 322335315)) (.spT (.lf 181091983 266954860) (.lf 215625803 318334446)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_54 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 199727620 313900284) (.lf 236714216 373541171)) (.spT (.lf 191369287 302312717) (.lf 227862965 361058638))) (.spC (.spT (.lf 185418687 293604183) (.lf 219755481 349401474)) (.spT (.lf 183193463 285610044) (.lf 217621933 340440570)))) (.spC (.spC (.spT (.lf 182045250 279438556) (.lf 216257931 333080660)) (.spT (.lf 181091292 274109166) (.lf 215624981 327173126))) (.spC (.spT (.lf 180915136 270164439) (.lf 215415231 322335315)) (.spT (.lf 181091983 266954860) (.lf 215625803 318334446))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B8_sub_54_p0 c4_B8_sub_54_p1)

private theorem c4_B8_sub_55_p0 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 378551771 601230533) (.lf 378551771 601230533)) (.lf 448653951 718651684)) (.spT (.spC (.lf 354134602 565322932) (.lf 354134602 565322932)) (.lf 421667247 677328294))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_55_p1 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 350271315 542846790) (.lf 417067241 648742769)) (.spT (.lf 350271315 526962393) (.lf 417067241 630414618))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_55 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 378551771 601230533) (.lf 378551771 601230533)) (.lf 448653951 718651684)) (.spT (.spC (.lf 354134602 565322932) (.lf 354134602 565322932)) (.lf 421667247 677328294))) (.spC (.spT (.lf 350271315 542846790) (.lf 417067241 648742769)) (.spT (.lf 350271315 526962393) (.lf 417067241 630414618)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B8_sub_55_p0 c4_B8_sub_55_p1)

theorem c4_B8_sub_56 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 707077425 1147666638) (.lf 707077425 1147666638)) (.lf 845849630 1375649546)) (.spT (.spC (.lf 674697244 1057495298) (.lf 674697244 1057495298)) (.lf 799641178 1263652789))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_57 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1302763288 2150457461) (.lf 1264596394 2071579215)) (.spC (.lf 1756727552 3092397710) (.lf 1733033731 2933310629))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B8_sub_59_p0 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14607232 21080643) (.lf 16806524 24264692)) (.spT (.lf 14578730 21029468) (.lf 16773730 24207303))) (.lf 21173756 30575972)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p1 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14537829 20980912) (.lf 16764343 24156969)) (.spT (.lf 14502543 20923517) (.lf 16723653 24091865))) (.lf 21122138 30462412)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p2 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14481289 20865641) (.lf 16699144 24029346)) (.spT (.lf 14485667 20823063) (.lf 16666655 23980613))) (.lf 21080924 30338730)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p3 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14457347 20773035) (.lf 16634072 23924412)) (.spT (.lf 14410813 20711317) (.lf 16617875 23859625))) (.lf 21019224 30215330)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p4 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14382556 20638696) (.lf 16585290 23813225)) (.spT (.lf 14354520 20580225) (.lf 16552960 23748565))) (.lf 20978009 30091807)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p5 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14340502 20547987) (.lf 16536795 23713233)) (.spT (.lf 14312548 20481628) (.lf 16504560 23640703))) (.lf 20916670 29989575)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p6 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14298571 20430963) (.lf 16488442 23586954)) (.spT (.lf 14270671 20388863) (.lf 16456269 23538695))) (.lf 20875857 29867135)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p7 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14249787 20336097) (.lf 16432187 23481320)) (.spT (.lf 14228903 20292541) (.lf 16408105 23433155))) (.lf 20835123 29765302)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p8 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14201714 20244521) (.lf 16376751 23379134)) (.spT (.lf 14187832 20199560) (.lf 16360743 23331108))) (.lf 20774983 29644977)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p9 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14160148 20148603) (.lf 16328819 23274041)) (.spT (.lf 14082571 20040007) (.lf 16312842 23226109))) (.lf 20734446 29543636)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p10 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14055039 20052716) (.lf 16280950 23168991)) (.spT (.lf 14041273 19944394) (.lf 16265004 23121153))) (.lf 20693910 29442275)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p11 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14013875 19957222) (.lf 16233267 23064371)) (.spT (.lf 13986397 19852283) (.lf 16201437 23016626))) (.lf 20653531 29341329)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p12 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13986744 19813676) (.lf 16201839 22978097)) (.spT (.lf 13959346 19772269) (.lf 16170102 22930492))) (.lf 20593356 29220898)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p13 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13945780 19718832) (.lf 16154388 22873986)) (.spT (.lf 13918435 19677505) (.lf 16122713 22826473))) (.lf 20553173 29120443)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p14 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13903977 19640140) (.lf 16105965 22785836)) (.spT (.lf 13883610 19597562) (.lf 16082372 22738650))) (.lf 20513070 29020183)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_59_p15 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13863296 19547904) (.lf 16058841 22684396)) (.spT (.lf 13836193 19514792) (.lf 16027445 22645152))) (.lf 20473044 28930126)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_59 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14607232 21080643) (.lf 16806524 24264692)) (.spT (.lf 14578730 21029468) (.lf 16773730 24207303))) (.lf 21173756 30575972)) (.spT (.spC (.spT (.lf 14537829 20980912) (.lf 16764343 24156969)) (.spT (.lf 14502543 20923517) (.lf 16723653 24091865))) (.lf 21122138 30462412))) (.spC (.spT (.spC (.spT (.lf 14481289 20865641) (.lf 16699144 24029346)) (.spT (.lf 14485667 20823063) (.lf 16666655 23980613))) (.lf 21080924 30338730)) (.spT (.spC (.spT (.lf 14457347 20773035) (.lf 16634072 23924412)) (.spT (.lf 14410813 20711317) (.lf 16617875 23859625))) (.lf 21019224 30215330)))) (.spC (.spC (.spT (.spC (.spT (.lf 14382556 20638696) (.lf 16585290 23813225)) (.spT (.lf 14354520 20580225) (.lf 16552960 23748565))) (.lf 20978009 30091807)) (.spT (.spC (.spT (.lf 14340502 20547987) (.lf 16536795 23713233)) (.spT (.lf 14312548 20481628) (.lf 16504560 23640703))) (.lf 20916670 29989575))) (.spC (.spT (.spC (.spT (.lf 14298571 20430963) (.lf 16488442 23586954)) (.spT (.lf 14270671 20388863) (.lf 16456269 23538695))) (.lf 20875857 29867135)) (.spT (.spC (.spT (.lf 14249787 20336097) (.lf 16432187 23481320)) (.spT (.lf 14228903 20292541) (.lf 16408105 23433155))) (.lf 20835123 29765302))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14201714 20244521) (.lf 16376751 23379134)) (.spT (.lf 14187832 20199560) (.lf 16360743 23331108))) (.lf 20774983 29644977)) (.spT (.spC (.spT (.lf 14160148 20148603) (.lf 16328819 23274041)) (.spT (.lf 14082571 20040007) (.lf 16312842 23226109))) (.lf 20734446 29543636))) (.spC (.spT (.spC (.spT (.lf 14055039 20052716) (.lf 16280950 23168991)) (.spT (.lf 14041273 19944394) (.lf 16265004 23121153))) (.lf 20693910 29442275)) (.spT (.spC (.spT (.lf 14013875 19957222) (.lf 16233267 23064371)) (.spT (.lf 13986397 19852283) (.lf 16201437 23016626))) (.lf 20653531 29341329)))) (.spC (.spC (.spT (.spC (.spT (.lf 13986744 19813676) (.lf 16201839 22978097)) (.spT (.lf 13959346 19772269) (.lf 16170102 22930492))) (.lf 20593356 29220898)) (.spT (.spC (.spT (.lf 13945780 19718832) (.lf 16154388 22873986)) (.spT (.lf 13918435 19677505) (.lf 16122713 22826473))) (.lf 20553173 29120443))) (.spC (.spT (.spC (.spT (.lf 13903977 19640140) (.lf 16105965 22785836)) (.spT (.lf 13883610 19597562) (.lf 16082372 22738650))) (.lf 20513070 29020183)) (.spT (.spC (.spT (.lf 13863296 19547904) (.lf 16058841 22684396)) (.spT (.lf 13836193 19514792) (.lf 16027445 22645152))) (.lf 20473044 28930126)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B8_sub_59_p0 c4_B8_sub_59_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B8_sub_59_p2 c4_B8_sub_59_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B8_sub_59_p4 c4_B8_sub_59_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B8_sub_59_p6 c4_B8_sub_59_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B8_sub_59_p8 c4_B8_sub_59_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B8_sub_59_p10 c4_B8_sub_59_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B8_sub_59_p12 c4_B8_sub_59_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B8_sub_59_p14 c4_B8_sub_59_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 107302499 167410749) (.lf 126006604 197435760)) (.spT (.lf 104947316 163299432) (.lf 123808815 193284380))) (.spC (.spT (.lf 102313243 160234320) (.lf 120701338 189466676)) (.spT (.lf 100140568 158058915) (.lf 118138182 186670506)))) (.spC (.spC (.spT (.lf 98678421 155179517) (.lf 115879247 183244022)) (.spT (.lf 98005832 152549984) (.lf 115089418 180423203))) (.spC (.spT (.lf 96542122 150255957) (.lf 114420293 177967122)) (.spT (.lf 96165740 148578790) (.lf 113974210 175736707))))) (.spC (.spC (.spC (.spT (.lf 96531794 147084740) (.lf 113358437 173653123)) (.spT (.lf 95807752 145282410) (.lf 113026656 171773032))) (.spC (.spT (.lf 95527885 143706811) (.lf 112696491 170120051)) (.spT (.lf 95341307 142327682) (.lf 112476380 168689334)))) (.spC (.spC (.spT (.lf 94903751 141353581) (.lf 112478519 167276365)) (.spT (.lf 95157266 140198202) (.lf 112259263 166070454))) (.spC (.spT (.lf 94718753 139101921) (.lf 112259263 164974173)) (.spT (.lf 94811252 138528942) (.lf 112368891 163987519)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 199727620 313900284) (.lf 236714216 373541171)) (.spT (.lf 191369287 302312717) (.lf 227862965 361058638))) (.spC (.spT (.lf 185418687 293604183) (.lf 219755481 349401474)) (.spT (.lf 183193463 285610044) (.lf 217621933 340440570)))) (.spC (.spC (.spT (.lf 182045250 279438556) (.lf 216257931 333080660)) (.spT (.lf 181091292 274109166) (.lf 215624981 327173126))) (.spC (.spT (.lf 180915136 270164439) (.lf 215415231 322335315)) (.spT (.lf 181091983 266954860) (.lf 215625803 318334446))))) = true) ∧
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 378551771 601230533) (.lf 378551771 601230533)) (.lf 448653951 718651684)) (.spT (.spC (.lf 354134602 565322932) (.lf 354134602 565322932)) (.lf 421667247 677328294))) (.spC (.spT (.lf 350271315 542846790) (.lf 417067241 648742769)) (.spT (.lf 350271315 526962393) (.lf 417067241 630414618)))) = true) ∧
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 707077425 1147666638) (.lf 707077425 1147666638)) (.lf 845849630 1375649546)) (.spT (.spC (.lf 674697244 1057495298) (.lf 674697244 1057495298)) (.lf 799641178 1263652789))) = true) ∧
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1302763288 2150457461) (.lf 1264596394 2071579215)) (.spC (.lf 1756727552 3092397710) (.lf 1733033731 2933310629))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14607232 21080643) (.lf 16806524 24264692)) (.spT (.lf 14578730 21029468) (.lf 16773730 24207303))) (.lf 21173756 30575972)) (.spT (.spC (.spT (.lf 14537829 20980912) (.lf 16764343 24156969)) (.spT (.lf 14502543 20923517) (.lf 16723653 24091865))) (.lf 21122138 30462412))) (.spC (.spT (.spC (.spT (.lf 14481289 20865641) (.lf 16699144 24029346)) (.spT (.lf 14485667 20823063) (.lf 16666655 23980613))) (.lf 21080924 30338730)) (.spT (.spC (.spT (.lf 14457347 20773035) (.lf 16634072 23924412)) (.spT (.lf 14410813 20711317) (.lf 16617875 23859625))) (.lf 21019224 30215330)))) (.spC (.spC (.spT (.spC (.spT (.lf 14382556 20638696) (.lf 16585290 23813225)) (.spT (.lf 14354520 20580225) (.lf 16552960 23748565))) (.lf 20978009 30091807)) (.spT (.spC (.spT (.lf 14340502 20547987) (.lf 16536795 23713233)) (.spT (.lf 14312548 20481628) (.lf 16504560 23640703))) (.lf 20916670 29989575))) (.spC (.spT (.spC (.spT (.lf 14298571 20430963) (.lf 16488442 23586954)) (.spT (.lf 14270671 20388863) (.lf 16456269 23538695))) (.lf 20875857 29867135)) (.spT (.spC (.spT (.lf 14249787 20336097) (.lf 16432187 23481320)) (.spT (.lf 14228903 20292541) (.lf 16408105 23433155))) (.lf 20835123 29765302))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14201714 20244521) (.lf 16376751 23379134)) (.spT (.lf 14187832 20199560) (.lf 16360743 23331108))) (.lf 20774983 29644977)) (.spT (.spC (.spT (.lf 14160148 20148603) (.lf 16328819 23274041)) (.spT (.lf 14082571 20040007) (.lf 16312842 23226109))) (.lf 20734446 29543636))) (.spC (.spT (.spC (.spT (.lf 14055039 20052716) (.lf 16280950 23168991)) (.spT (.lf 14041273 19944394) (.lf 16265004 23121153))) (.lf 20693910 29442275)) (.spT (.spC (.spT (.lf 14013875 19957222) (.lf 16233267 23064371)) (.spT (.lf 13986397 19852283) (.lf 16201437 23016626))) (.lf 20653531 29341329)))) (.spC (.spC (.spT (.spC (.spT (.lf 13986744 19813676) (.lf 16201839 22978097)) (.spT (.lf 13959346 19772269) (.lf 16170102 22930492))) (.lf 20593356 29220898)) (.spT (.spC (.spT (.lf 13945780 19718832) (.lf 16154388 22873986)) (.spT (.lf 13918435 19677505) (.lf 16122713 22826473))) (.lf 20553173 29120443))) (.spC (.spT (.spC (.spT (.lf 13903977 19640140) (.lf 16105965 22785836)) (.spT (.lf 13883610 19597562) (.lf 16082372 22738650))) (.lf 20513070 29020183)) (.spT (.spC (.spT (.lf 13863296 19547904) (.lf 16058841 22684396)) (.spT (.lf 13836193 19514792) (.lf 16027445 22645152))) (.lf 20473044 28930126)))))) = true) :=
  ⟨c4_B8_sub_53, c4_B8_sub_54, c4_B8_sub_55, c4_B8_sub_56, c4_B8_sub_57, c4_B8_bot_s1_1, c4_B8_sub_59⟩

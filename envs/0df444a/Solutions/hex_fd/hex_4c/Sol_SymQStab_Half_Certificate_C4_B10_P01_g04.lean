-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:17.053143+00:00
-- url     : https://prove2.me/submissions/dbd83d34-7a98-4b5b-94df-568fbc6d2c0e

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

private theorem c4_B10_sub_53_p0 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99350301 168594990) (.lf 116668243 198673521)) (.spT (.lf 98287214 164377221) (.lf 115419848 194133901))) (.spC (.spT (.lf 96072217 161438575) (.lf 112818750 189643263)) (.spT (.lf 93846606 158399629) (.lf 110205188 186811904)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_53_p1 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92788597 155360170) (.lf 108962756 183452131)) (.spT (.lf 92156152 152686995) (.lf 108220069 180587482))) (.spC (.spT (.lf 91200084 150538897) (.lf 107590883 177856895)) (.spT (.lf 90844528 148338383) (.lf 107171425 175549878)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_53_p2 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 90521488 146763677) (.lf 106790326 173461258)) (.spT (.lf 90256805 144864141) (.lf 106478074 171483660))) (.spC (.spT (.lf 90080801 143618016) (.lf 106270438 169770507)) (.spT (.lf 89948911 142100371) (.lf 106114845 168214571)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_53_p3 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 89905782 141139329) (.lf 106063964 166826696)) (.spT (.lf 89698626 139792814) (.lf 106063964 165480180))) (.spC (.spT (.lf 89491300 138656232) (.lf 106063762 164343550)) (.spT (.lf 89578779 137594331) (.lf 106167442 163306758)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_53 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 99350301 168594990) (.lf 116668243 198673521)) (.spT (.lf 98287214 164377221) (.lf 115419848 194133901))) (.spC (.spT (.lf 96072217 161438575) (.lf 112818750 189643263)) (.spT (.lf 93846606 158399629) (.lf 110205188 186811904)))) (.spC (.spC (.spT (.lf 92788597 155360170) (.lf 108962756 183452131)) (.spT (.lf 92156152 152686995) (.lf 108220069 180587482))) (.spC (.spT (.lf 91200084 150538897) (.lf 107590883 177856895)) (.spT (.lf 90844528 148338383) (.lf 107171425 175549878))))) (.spC (.spC (.spC (.spT (.lf 90521488 146763677) (.lf 106790326 173461258)) (.spT (.lf 90256805 144864141) (.lf 106478074 171483660))) (.spC (.spT (.lf 90080801 143618016) (.lf 106270438 169770507)) (.spT (.lf 89948911 142100371) (.lf 106114845 168214571)))) (.spC (.spC (.spT (.lf 89905782 141139329) (.lf 106063964 166826696)) (.spT (.lf 89698626 139792814) (.lf 106063964 165480180))) (.spC (.spT (.lf 89491300 138656232) (.lf 106063762 164343550)) (.spT (.lf 89578779 137594331) (.lf 106167442 163306758)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B10_sub_53_p0 c4_B10_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B10_sub_53_p2 c4_B10_sub_53_p3))

private theorem c4_B10_sub_54_p0 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 185389058 315843244) (.lf 219720365 375923032)) (.spT (.lf 179304861 304611008) (.lf 212509465 360228720))) (.spC (.spT (.lf 174311772 292997905) (.lf 206591729 349487831)) (.spT (.lf 172154541 285392647) (.lf 204984011 339841525)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_54_p1 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 171904951 279940420) (.lf 203739201 332466932)) (.spT (.lf 171485875 273909606) (.lf 203242518 326308068))) (.spC (.spT (.lf 170691959 269538024) (.lf 203242518 321142569)) (.spT (.lf 171192522 266010801) (.lf 203838537 316970435)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_54 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 185389058 315843244) (.lf 219720365 375923032)) (.spT (.lf 179304861 304611008) (.lf 212509465 360228720))) (.spC (.spT (.lf 174311772 292997905) (.lf 206591729 349487831)) (.spT (.lf 172154541 285392647) (.lf 204984011 339841525)))) (.spC (.spC (.spT (.lf 171904951 279940420) (.lf 203739201 332466932)) (.spT (.lf 171485875 273909606) (.lf 203242518 326308068))) (.spC (.spT (.lf 170691959 269538024) (.lf 203242518 321142569)) (.spT (.lf 171192522 266010801) (.lf 203838537 316970435))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B10_sub_54_p0 c4_B10_sub_54_p1)

private theorem c4_B10_sub_55_p0 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 351802117 603737151) (.lf 351802117 603737151)) (.lf 417918061 722092852)) (.spT (.lf 333105459 565595352) (.lf 396627895 677146947))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_55_p1 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 331866547 541294422) (.lf 393323315 647307346)) (.spT (.lf 330975304 524768913) (.lf 394091524 627910054))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_55 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 351802117 603737151) (.lf 351802117 603737151)) (.lf 417918061 722092852)) (.spT (.lf 333105459 565595352) (.lf 396627895 677146947))) (.spC (.spT (.lf 331866547 541294422) (.lf 393323315 647307346)) (.spT (.lf 330975304 524768913) (.lf 394091524 627910054)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B10_sub_55_p0 c4_B10_sub_55_p1)

theorem c4_B10_sub_56 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 660764841 1149482329) (.lf 660764841 1149482329)) (.lf 786771159 1379981692)) (.spT (.spC (.lf 637060453 1052485198) (.lf 637060453 1052485198)) (.lf 755034611 1258939975))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_57 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1211353317 2141970313) (.lf 1197157770 2066260731)) (.spC (.lf 1637570225 2943931074) (.lf 1637570225 2943931074))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_59_p0 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13836261 20999661) (.lf 15883779 24164007)) (.spT (.lf 13809263 20943850) (.lf 15852786 24102022))) (.lf 20011233 30449198)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p1 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 15759334 23915315) (.spT (.lf 13706335 20828123) (.lf 15805504 23976875))) (.lf 19972225 30312669)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p2 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13679539 20766710) (.lf 15774604 23909306)) (.spT (.lf 13666232 20739077) (.lf 15759259 23878616))) (.lf 19913789 30195872)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p3 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13639566 20671590) (.lf 15728509 23805004)) (.spT (.lf 13626285 20628696) (.lf 15713194 23759059))) (.lf 19874933 30079304)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p4 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13592992 20571478) (.lf 15674801 23694192)) (.spT (.lf 13579743 20513411) (.lf 15659523 23633082))) (.lf 19826371 29953161)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p5 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13559854 20468682) (.lf 15636588 23583783)) (.spT (.lf 13533422 20360452) (.lf 15606108 23530442))) (.lf 19778038 29827494)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p6 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13520205 20363074) (.lf 15590867 23469067)) (.spT (.lf 13493824 20262719) (.lf 15560446 23423435))) (.lf 19739446 29731016)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p7 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13480660 20208105) (.lf 15545265 23365737)) (.spT (.lf 13400278 20159597) (.lf 15522494 23312604))) (.lf 19700930 29615468)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p8 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13380782 20113916) (.lf 15499911 23262336)) (.spT (.lf 13354622 20059466) (.lf 15469608 23201730))) (.lf 19662653 29499924)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p9 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13341657 20026375) (.lf 15454589 23165588)) (.spT (.lf 13315574 19972083) (.lf 15424375 23105160))) (.lf 19605160 29384937)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p10 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13302608 19917895) (.lf 15409356 23047921)) (.spT (.lf 13283084 19877256) (.lf 15386740 23002688))) (.lf 19566906 29270213)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p11 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13263661 19828704) (.lf 15364241 22949565)) (.spT (.lf 13250670 19786616) (.lf 15349193 22904421))) (.lf 19528726 29174764)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p12 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13224613 19735110) (.lf 15319008 22846784)) (.spT (.lf 13211647 19693105) (.lf 15303990 22801728))) (.lf 19490323 29059740)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p13 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13196246 19643695) (.lf 15286149 22748694)) (.spT (.lf 13170622 19605201) (.lf 15256468 22704171))) (.lf 19452293 28964666)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p14 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13157711 19525421) (.lf 15241511 22651121)) (.spT (.lf 13144924 19484023) (.lf 15226699 22606685))) (.lf 19414337 28869776)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_59_p15 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13119275 19440432) (.lf 15196988 22557002)) (.spT (.lf 13076860 19391723) (.lf 15182205 22505261))) (.lf 19376456 28756131)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_59 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13836261 20999661) (.lf 15883779 24164007)) (.spT (.lf 13809263 20943850) (.lf 15852786 24102022))) (.lf 20011233 30449198)) (.spT (.spC (.lf 15759334 23915315) (.spT (.lf 13706335 20828123) (.lf 15805504 23976875))) (.lf 19972225 30312669))) (.spC (.spT (.spC (.spT (.lf 13679539 20766710) (.lf 15774604 23909306)) (.spT (.lf 13666232 20739077) (.lf 15759259 23878616))) (.lf 19913789 30195872)) (.spT (.spC (.spT (.lf 13639566 20671590) (.lf 15728509 23805004)) (.spT (.lf 13626285 20628696) (.lf 15713194 23759059))) (.lf 19874933 30079304)))) (.spC (.spC (.spT (.spC (.spT (.lf 13592992 20571478) (.lf 15674801 23694192)) (.spT (.lf 13579743 20513411) (.lf 15659523 23633082))) (.lf 19826371 29953161)) (.spT (.spC (.spT (.lf 13559854 20468682) (.lf 15636588 23583783)) (.spT (.lf 13533422 20360452) (.lf 15606108 23530442))) (.lf 19778038 29827494))) (.spC (.spT (.spC (.spT (.lf 13520205 20363074) (.lf 15590867 23469067)) (.spT (.lf 13493824 20262719) (.lf 15560446 23423435))) (.lf 19739446 29731016)) (.spT (.spC (.spT (.lf 13480660 20208105) (.lf 15545265 23365737)) (.spT (.lf 13400278 20159597) (.lf 15522494 23312604))) (.lf 19700930 29615468))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13380782 20113916) (.lf 15499911 23262336)) (.spT (.lf 13354622 20059466) (.lf 15469608 23201730))) (.lf 19662653 29499924)) (.spT (.spC (.spT (.lf 13341657 20026375) (.lf 15454589 23165588)) (.spT (.lf 13315574 19972083) (.lf 15424375 23105160))) (.lf 19605160 29384937))) (.spC (.spT (.spC (.spT (.lf 13302608 19917895) (.lf 15409356 23047921)) (.spT (.lf 13283084 19877256) (.lf 15386740 23002688))) (.lf 19566906 29270213)) (.spT (.spC (.spT (.lf 13263661 19828704) (.lf 15364241 22949565)) (.spT (.lf 13250670 19786616) (.lf 15349193 22904421))) (.lf 19528726 29174764)))) (.spC (.spC (.spT (.spC (.spT (.lf 13224613 19735110) (.lf 15319008 22846784)) (.spT (.lf 13211647 19693105) (.lf 15303990 22801728))) (.lf 19490323 29059740)) (.spT (.spC (.spT (.lf 13196246 19643695) (.lf 15286149 22748694)) (.spT (.lf 13170622 19605201) (.lf 15256468 22704171))) (.lf 19452293 28964666))) (.spC (.spT (.spC (.spT (.lf 13157711 19525421) (.lf 15241511 22651121)) (.spT (.lf 13144924 19484023) (.lf 15226699 22606685))) (.lf 19414337 28869776)) (.spT (.spC (.spT (.lf 13119275 19440432) (.lf 15196988 22557002)) (.spT (.lf 13076860 19391723) (.lf 15182205 22505261))) (.lf 19376456 28756131)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B10_sub_59_p0 c4_B10_sub_59_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B10_sub_59_p2 c4_B10_sub_59_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B10_sub_59_p4 c4_B10_sub_59_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B10_sub_59_p6 c4_B10_sub_59_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B10_sub_59_p8 c4_B10_sub_59_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B10_sub_59_p10 c4_B10_sub_59_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B10_sub_59_p12 c4_B10_sub_59_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B10_sub_59_p14 c4_B10_sub_59_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 99350301 168594990) (.lf 116668243 198673521)) (.spT (.lf 98287214 164377221) (.lf 115419848 194133901))) (.spC (.spT (.lf 96072217 161438575) (.lf 112818750 189643263)) (.spT (.lf 93846606 158399629) (.lf 110205188 186811904)))) (.spC (.spC (.spT (.lf 92788597 155360170) (.lf 108962756 183452131)) (.spT (.lf 92156152 152686995) (.lf 108220069 180587482))) (.spC (.spT (.lf 91200084 150538897) (.lf 107590883 177856895)) (.spT (.lf 90844528 148338383) (.lf 107171425 175549878))))) (.spC (.spC (.spC (.spT (.lf 90521488 146763677) (.lf 106790326 173461258)) (.spT (.lf 90256805 144864141) (.lf 106478074 171483660))) (.spC (.spT (.lf 90080801 143618016) (.lf 106270438 169770507)) (.spT (.lf 89948911 142100371) (.lf 106114845 168214571)))) (.spC (.spC (.spT (.lf 89905782 141139329) (.lf 106063964 166826696)) (.spT (.lf 89698626 139792814) (.lf 106063964 165480180))) (.spC (.spT (.lf 89491300 138656232) (.lf 106063762 164343550)) (.spT (.lf 89578779 137594331) (.lf 106167442 163306758)))))) = true) ∧
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 185389058 315843244) (.lf 219720365 375923032)) (.spT (.lf 179304861 304611008) (.lf 212509465 360228720))) (.spC (.spT (.lf 174311772 292997905) (.lf 206591729 349487831)) (.spT (.lf 172154541 285392647) (.lf 204984011 339841525)))) (.spC (.spC (.spT (.lf 171904951 279940420) (.lf 203739201 332466932)) (.spT (.lf 171485875 273909606) (.lf 203242518 326308068))) (.spC (.spT (.lf 170691959 269538024) (.lf 203242518 321142569)) (.spT (.lf 171192522 266010801) (.lf 203838537 316970435))))) = true) ∧
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 351802117 603737151) (.lf 351802117 603737151)) (.lf 417918061 722092852)) (.spT (.lf 333105459 565595352) (.lf 396627895 677146947))) (.spC (.spT (.lf 331866547 541294422) (.lf 393323315 647307346)) (.spT (.lf 330975304 524768913) (.lf 394091524 627910054)))) = true) ∧
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 660764841 1149482329) (.lf 660764841 1149482329)) (.lf 786771159 1379981692)) (.spT (.spC (.lf 637060453 1052485198) (.lf 637060453 1052485198)) (.lf 755034611 1258939975))) = true) ∧
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1211353317 2141970313) (.lf 1197157770 2066260731)) (.spC (.lf 1637570225 2943931074) (.lf 1637570225 2943931074))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13836261 20999661) (.lf 15883779 24164007)) (.spT (.lf 13809263 20943850) (.lf 15852786 24102022))) (.lf 20011233 30449198)) (.spT (.spC (.lf 15759334 23915315) (.spT (.lf 13706335 20828123) (.lf 15805504 23976875))) (.lf 19972225 30312669))) (.spC (.spT (.spC (.spT (.lf 13679539 20766710) (.lf 15774604 23909306)) (.spT (.lf 13666232 20739077) (.lf 15759259 23878616))) (.lf 19913789 30195872)) (.spT (.spC (.spT (.lf 13639566 20671590) (.lf 15728509 23805004)) (.spT (.lf 13626285 20628696) (.lf 15713194 23759059))) (.lf 19874933 30079304)))) (.spC (.spC (.spT (.spC (.spT (.lf 13592992 20571478) (.lf 15674801 23694192)) (.spT (.lf 13579743 20513411) (.lf 15659523 23633082))) (.lf 19826371 29953161)) (.spT (.spC (.spT (.lf 13559854 20468682) (.lf 15636588 23583783)) (.spT (.lf 13533422 20360452) (.lf 15606108 23530442))) (.lf 19778038 29827494))) (.spC (.spT (.spC (.spT (.lf 13520205 20363074) (.lf 15590867 23469067)) (.spT (.lf 13493824 20262719) (.lf 15560446 23423435))) (.lf 19739446 29731016)) (.spT (.spC (.spT (.lf 13480660 20208105) (.lf 15545265 23365737)) (.spT (.lf 13400278 20159597) (.lf 15522494 23312604))) (.lf 19700930 29615468))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13380782 20113916) (.lf 15499911 23262336)) (.spT (.lf 13354622 20059466) (.lf 15469608 23201730))) (.lf 19662653 29499924)) (.spT (.spC (.spT (.lf 13341657 20026375) (.lf 15454589 23165588)) (.spT (.lf 13315574 19972083) (.lf 15424375 23105160))) (.lf 19605160 29384937))) (.spC (.spT (.spC (.spT (.lf 13302608 19917895) (.lf 15409356 23047921)) (.spT (.lf 13283084 19877256) (.lf 15386740 23002688))) (.lf 19566906 29270213)) (.spT (.spC (.spT (.lf 13263661 19828704) (.lf 15364241 22949565)) (.spT (.lf 13250670 19786616) (.lf 15349193 22904421))) (.lf 19528726 29174764)))) (.spC (.spC (.spT (.spC (.spT (.lf 13224613 19735110) (.lf 15319008 22846784)) (.spT (.lf 13211647 19693105) (.lf 15303990 22801728))) (.lf 19490323 29059740)) (.spT (.spC (.spT (.lf 13196246 19643695) (.lf 15286149 22748694)) (.spT (.lf 13170622 19605201) (.lf 15256468 22704171))) (.lf 19452293 28964666))) (.spC (.spT (.spC (.spT (.lf 13157711 19525421) (.lf 15241511 22651121)) (.spT (.lf 13144924 19484023) (.lf 15226699 22606685))) (.lf 19414337 28869776)) (.spT (.spC (.spT (.lf 13119275 19440432) (.lf 15196988 22557002)) (.spT (.lf 13076860 19391723) (.lf 15182205 22505261))) (.lf 19376456 28756131)))))) = true) :=
  ⟨c4_B10_sub_53, c4_B10_sub_54, c4_B10_sub_55, c4_B10_sub_56, c4_B10_sub_57, c4_B10_bot_s1_1, c4_B10_sub_59⟩

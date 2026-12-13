-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:42.822966+00:00
-- url     : https://prove2.me/submissions/f989d3a1-dec4-4bd8-98e3-71abdbb0eb26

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_90_p0 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67708742 78201223) (.lf 78431846 90762574)) (.spT (.lf 67940508 78234932) (.lf 78700317 90839280))) (.spC (.spT (.lf 68206943 78571365) (.lf 79008947 90916513)) (.spT (.lf 68440528 78451552) (.lf 79279526 90993821)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_90_p1 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68707329 78518171) (.lf 79588581 91109333)) (.spT (.lf 68976243 78585703) (.lf 79900082 91226146))) (.spC (.spT (.lf 69212283 78659641) (.lf 80173504 91343340)) (.spT (.lf 69359755 78760689) (.lf 80526519 91500236)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_90_p2 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69628516 78827043) (.lf 80838550 91615954)) (.spT (.lf 69901035 78935185) (.lf 81154943 91774151))) (.spC (.spT (.lf 70209039 79037547) (.lf 81512535 91933085)) (.spT (.lf 70483829 79306418) (.lf 81831566 92092600)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_90_p3 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70828690 79403779) (.lf 82231948 92252521)) (.spT (.lf 71060205 79467842) (.lf 82594381 92453873))) (.spC (.spT (.lf 71372890 79612466) (.lf 82957820 92655639)) (.spT (.lf 71640834 79751652) (.lf 83363879 92858668)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_90 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 67708742 78201223) (.lf 78431846 90762574)) (.spT (.lf 67940508 78234932) (.lf 78700317 90839280))) (.spC (.spT (.lf 68206943 78571365) (.lf 79008947 90916513)) (.spT (.lf 68440528 78451552) (.lf 79279526 90993821)))) (.spC (.spC (.spT (.lf 68707329 78518171) (.lf 79588581 91109333)) (.spT (.lf 68976243 78585703) (.lf 79900082 91226146))) (.spC (.spT (.lf 69212283 78659641) (.lf 80173504 91343340)) (.spT (.lf 69359755 78760689) (.lf 80526519 91500236))))) (.spC (.spC (.spC (.spT (.lf 69628516 78827043) (.lf 80838550 91615954)) (.spT (.lf 69901035 78935185) (.lf 81154943 91774151))) (.spC (.spT (.lf 70209039 79037547) (.lf 81512535 91933085)) (.spT (.lf 70483829 79306418) (.lf 81831566 92092600)))) (.spC (.spC (.spT (.lf 70828690 79403779) (.lf 82231948 92252521)) (.spT (.lf 71060205 79467842) (.lf 82594381 92453873))) (.spC (.spT (.lf 71372890 79612466) (.lf 82957820 92655639)) (.spT (.lf 71640834 79751652) (.lf 83363879 92858668)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B5_sub_90_p0 c4_B5_sub_90_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B5_sub_90_p2 c4_B5_sub_90_p3))

private theorem c4_B5_sub_91_p0 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 121509207 140958064) (.lf 142689710 165482858)) (.spT (.lf 122700473 140854238) (.lf 144088629 166182318))) (.spC (.spT (.lf 123784362 141766163) (.lf 145361452 166750163)) (.spT (.lf 124546653 142352370) (.lf 146930614 167606069)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_91_p1 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 126102465 142730758) (.lf 148083629 168182632)) (.spT (.lf 126880363 143328529) (.lf 149683747 169055423))) (.spC (.spT (.lf 128838416 143928722) (.lf 151296489 169932806)) (.spT (.lf 129759172 144811161) (.lf 153079944 171121776)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_91 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 121509207 140958064) (.lf 142689710 165482858)) (.spT (.lf 122700473 140854238) (.lf 144088629 166182318))) (.spC (.spT (.lf 123784362 141766163) (.lf 145361452 166750163)) (.spT (.lf 124546653 142352370) (.lf 146930614 167606069)))) (.spC (.spC (.spT (.lf 126102465 142730758) (.lf 148083629 168182632)) (.spT (.lf 126880363 143328529) (.lf 149683747 169055423))) (.spC (.spT (.lf 128838416 143928722) (.lf 151296489 169932806)) (.spT (.lf 129759172 144811161) (.lf 153079944 171121776))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B5_sub_91_p0 c4_B5_sub_91_p1)

private theorem c4_B5_sub_92_p0 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 228716221 265700579) (.lf 228716221 265700579)) (.lf 271071076 315467534)) (.spT (.lf 233688313 267832970) (.lf 276963926 318681816))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_92_p1 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 238739641 271111022) (.lf 282950685 321953724)) (.spT (.lf 243929633 273920084) (.lf 289101787 325868061))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_92 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 228716221 265700579) (.lf 228716221 265700579)) (.lf 271071076 315467534)) (.spT (.lf 233688313 267832970) (.lf 276963926 318681816))) (.spC (.spT (.lf 238739641 271111022) (.lf 282950685 321953724)) (.spT (.lf 243929633 273920084) (.lf 289101787 325868061)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B5_sub_92_p0 c4_B5_sub_92_p1)

theorem c4_B5_sub_93 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 438203225 514240118) (.lf 443399311 517271168)) (.lf 608647665 715363916)) (.spT (.spC (.lf 458014264 525769013) (.lf 462531170 529382538)) (.lf 636787100 731605468))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_94 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 769212100 913266305) (.lf 848785765 1009417817)) (.spT (.lf 806259121 932610435) (.lf 887751978 1031442198))) (.spC (.lf 1177930732 1402210076) (.lf 1177930732 1402210076))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_95 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1469796778 1777432397) (.lf 1746168821 2129178634)) (.spT (.lf 1996788015 2465307567) (.lf 2227821339 2778852793))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B5_sub_97_p0 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17331410 19239773) (.lf 20259548 22484467)) (.spT (.lf 17314476 19203355) (.lf 20239753 22444878))) (.lf 32012448 35535145)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p1 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17297592 19182307) (.lf 20220017 22420670)) (.spT (.lf 17210196 19144378) (.lf 20210139 22381158))) (.lf 31949985 35445884)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p2 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17262418 19109550) (.lf 20178899 22341327)) (.spT (.lf 17245593 19083199) (.lf 20159232 22311826))) (.lf 31887643 35331342)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p3 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17221738 19043834) (.lf 20131347 22267995)) (.spT (.lf 17204904 19017467) (.lf 20111668 22238477))) (.lf 31825423 35191670)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p4 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17118012 18981020) (.lf 20101886 22200463)) (.spT (.lf 17101287 18954705) (.lf 20082245 22171003))) (.lf 31763324 35077722)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p5 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17084611 18923960) (.lf 20062663 22137121)) (.spT (.lf 17076265 18896127) (.lf 20052862 22107718))) (.lf 31701347 34989254)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p6 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17049869 18861510) (.lf 20021865 22068137)) (.spT (.lf 17033252 18825607) (.lf 20002350 22029108))) (.lf 31639490 34875653)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p7 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17016601 18801769) (.lf 19982798 22002139)) (.spT (.lf 17000016 18765935) (.lf 19963322 21963186))) (.lf 31628118 34774927)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p8 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16983394 18735256) (.lf 19943802 21929381)) (.spT (.lf 16966841 18709212) (.lf 19924363 21900223))) (.lf 31566396 34686962)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p9 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16958540 18682457) (.lf 19914616 21871907)) (.spT (.lf 16942011 18646745) (.lf 19895206 21833087))) (.lf 31419818 34539550)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p10 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17003114 18691038) (.lf 19875786 21796630)) (.spT (.lf 16908978 18597129) (.lf 19856414 21777258))) (.lf 31458743 34439574)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p11 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16900693 18564743) (.lf 19846686 21743313)) (.spT (.lf 16961671 18529153) (.lf 19827342 21704626))) (.lf 31412684 34367747)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p12 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16945188 18505696) (.lf 19808073 21678083)) (.spT (.lf 16928672 18479829) (.lf 19788767 21649124))) (.lf 31351569 34268302)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p13 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16912124 18456168) (.lf 19769423 21622364)) (.spT (.lf 16912124 18427265) (.lf 19769423 21593462))) (.lf 31290396 34168749)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p14 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16887350 18395250) (.lf 19740464 21556808)) (.spT (.lf 16870891 18369471) (.lf 19721224 21527948))) (.lf 31244560 34084814)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_97_p15 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16862625 18344056) (.lf 19711562 21500986)) (.spT (.lf 16846190 18318315) (.lf 19692350 21472168))) (.lf 31198814 34001044)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_97 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17331410 19239773) (.lf 20259548 22484467)) (.spT (.lf 17314476 19203355) (.lf 20239753 22444878))) (.lf 32012448 35535145)) (.spT (.spC (.spT (.lf 17297592 19182307) (.lf 20220017 22420670)) (.spT (.lf 17210196 19144378) (.lf 20210139 22381158))) (.lf 31949985 35445884))) (.spC (.spT (.spC (.spT (.lf 17262418 19109550) (.lf 20178899 22341327)) (.spT (.lf 17245593 19083199) (.lf 20159232 22311826))) (.lf 31887643 35331342)) (.spT (.spC (.spT (.lf 17221738 19043834) (.lf 20131347 22267995)) (.spT (.lf 17204904 19017467) (.lf 20111668 22238477))) (.lf 31825423 35191670)))) (.spC (.spC (.spT (.spC (.spT (.lf 17118012 18981020) (.lf 20101886 22200463)) (.spT (.lf 17101287 18954705) (.lf 20082245 22171003))) (.lf 31763324 35077722)) (.spT (.spC (.spT (.lf 17084611 18923960) (.lf 20062663 22137121)) (.spT (.lf 17076265 18896127) (.lf 20052862 22107718))) (.lf 31701347 34989254))) (.spC (.spT (.spC (.spT (.lf 17049869 18861510) (.lf 20021865 22068137)) (.spT (.lf 17033252 18825607) (.lf 20002350 22029108))) (.lf 31639490 34875653)) (.spT (.spC (.spT (.lf 17016601 18801769) (.lf 19982798 22002139)) (.spT (.lf 17000016 18765935) (.lf 19963322 21963186))) (.lf 31628118 34774927))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16983394 18735256) (.lf 19943802 21929381)) (.spT (.lf 16966841 18709212) (.lf 19924363 21900223))) (.lf 31566396 34686962)) (.spT (.spC (.spT (.lf 16958540 18682457) (.lf 19914616 21871907)) (.spT (.lf 16942011 18646745) (.lf 19895206 21833087))) (.lf 31419818 34539550))) (.spC (.spT (.spC (.spT (.lf 17003114 18691038) (.lf 19875786 21796630)) (.spT (.lf 16908978 18597129) (.lf 19856414 21777258))) (.lf 31458743 34439574)) (.spT (.spC (.spT (.lf 16900693 18564743) (.lf 19846686 21743313)) (.spT (.lf 16961671 18529153) (.lf 19827342 21704626))) (.lf 31412684 34367747)))) (.spC (.spC (.spT (.spC (.spT (.lf 16945188 18505696) (.lf 19808073 21678083)) (.spT (.lf 16928672 18479829) (.lf 19788767 21649124))) (.lf 31351569 34268302)) (.spT (.spC (.spT (.lf 16912124 18456168) (.lf 19769423 21622364)) (.spT (.lf 16912124 18427265) (.lf 19769423 21593462))) (.lf 31290396 34168749))) (.spC (.spT (.spC (.spT (.lf 16887350 18395250) (.lf 19740464 21556808)) (.spT (.lf 16870891 18369471) (.lf 19721224 21527948))) (.lf 31244560 34084814)) (.spT (.spC (.spT (.lf 16862625 18344056) (.lf 19711562 21500986)) (.spT (.lf 16846190 18318315) (.lf 19692350 21472168))) (.lf 31198814 34001044)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B5_sub_97_p0 c4_B5_sub_97_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B5_sub_97_p2 c4_B5_sub_97_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B5_sub_97_p4 c4_B5_sub_97_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B5_sub_97_p6 c4_B5_sub_97_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B5_sub_97_p8 c4_B5_sub_97_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B5_sub_97_p10 c4_B5_sub_97_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B5_sub_97_p12 c4_B5_sub_97_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B5_sub_97_p14 c4_B5_sub_97_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 67708742 78201223) (.lf 78431846 90762574)) (.spT (.lf 67940508 78234932) (.lf 78700317 90839280))) (.spC (.spT (.lf 68206943 78571365) (.lf 79008947 90916513)) (.spT (.lf 68440528 78451552) (.lf 79279526 90993821)))) (.spC (.spC (.spT (.lf 68707329 78518171) (.lf 79588581 91109333)) (.spT (.lf 68976243 78585703) (.lf 79900082 91226146))) (.spC (.spT (.lf 69212283 78659641) (.lf 80173504 91343340)) (.spT (.lf 69359755 78760689) (.lf 80526519 91500236))))) (.spC (.spC (.spC (.spT (.lf 69628516 78827043) (.lf 80838550 91615954)) (.spT (.lf 69901035 78935185) (.lf 81154943 91774151))) (.spC (.spT (.lf 70209039 79037547) (.lf 81512535 91933085)) (.spT (.lf 70483829 79306418) (.lf 81831566 92092600)))) (.spC (.spC (.spT (.lf 70828690 79403779) (.lf 82231948 92252521)) (.spT (.lf 71060205 79467842) (.lf 82594381 92453873))) (.spC (.spT (.lf 71372890 79612466) (.lf 82957820 92655639)) (.spT (.lf 71640834 79751652) (.lf 83363879 92858668)))))) = true) ∧
    (evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 121509207 140958064) (.lf 142689710 165482858)) (.spT (.lf 122700473 140854238) (.lf 144088629 166182318))) (.spC (.spT (.lf 123784362 141766163) (.lf 145361452 166750163)) (.spT (.lf 124546653 142352370) (.lf 146930614 167606069)))) (.spC (.spC (.spT (.lf 126102465 142730758) (.lf 148083629 168182632)) (.spT (.lf 126880363 143328529) (.lf 149683747 169055423))) (.spC (.spT (.lf 128838416 143928722) (.lf 151296489 169932806)) (.spT (.lf 129759172 144811161) (.lf 153079944 171121776))))) = true) ∧
    (evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 228716221 265700579) (.lf 228716221 265700579)) (.lf 271071076 315467534)) (.spT (.lf 233688313 267832970) (.lf 276963926 318681816))) (.spC (.spT (.lf 238739641 271111022) (.lf 282950685 321953724)) (.spT (.lf 243929633 273920084) (.lf 289101787 325868061)))) = true) ∧
    (evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 438203225 514240118) (.lf 443399311 517271168)) (.lf 608647665 715363916)) (.spT (.spC (.lf 458014264 525769013) (.lf 462531170 529382538)) (.lf 636787100 731605468))) = true) ∧
    (evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 769212100 913266305) (.lf 848785765 1009417817)) (.spT (.lf 806259121 932610435) (.lf 887751978 1031442198))) (.spC (.lf 1177930732 1402210076) (.lf 1177930732 1402210076))) = true) ∧
    (evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1469796778 1777432397) (.lf 1746168821 2129178634)) (.spT (.lf 1996788015 2465307567) (.lf 2227821339 2778852793))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17331410 19239773) (.lf 20259548 22484467)) (.spT (.lf 17314476 19203355) (.lf 20239753 22444878))) (.lf 32012448 35535145)) (.spT (.spC (.spT (.lf 17297592 19182307) (.lf 20220017 22420670)) (.spT (.lf 17210196 19144378) (.lf 20210139 22381158))) (.lf 31949985 35445884))) (.spC (.spT (.spC (.spT (.lf 17262418 19109550) (.lf 20178899 22341327)) (.spT (.lf 17245593 19083199) (.lf 20159232 22311826))) (.lf 31887643 35331342)) (.spT (.spC (.spT (.lf 17221738 19043834) (.lf 20131347 22267995)) (.spT (.lf 17204904 19017467) (.lf 20111668 22238477))) (.lf 31825423 35191670)))) (.spC (.spC (.spT (.spC (.spT (.lf 17118012 18981020) (.lf 20101886 22200463)) (.spT (.lf 17101287 18954705) (.lf 20082245 22171003))) (.lf 31763324 35077722)) (.spT (.spC (.spT (.lf 17084611 18923960) (.lf 20062663 22137121)) (.spT (.lf 17076265 18896127) (.lf 20052862 22107718))) (.lf 31701347 34989254))) (.spC (.spT (.spC (.spT (.lf 17049869 18861510) (.lf 20021865 22068137)) (.spT (.lf 17033252 18825607) (.lf 20002350 22029108))) (.lf 31639490 34875653)) (.spT (.spC (.spT (.lf 17016601 18801769) (.lf 19982798 22002139)) (.spT (.lf 17000016 18765935) (.lf 19963322 21963186))) (.lf 31628118 34774927))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16983394 18735256) (.lf 19943802 21929381)) (.spT (.lf 16966841 18709212) (.lf 19924363 21900223))) (.lf 31566396 34686962)) (.spT (.spC (.spT (.lf 16958540 18682457) (.lf 19914616 21871907)) (.spT (.lf 16942011 18646745) (.lf 19895206 21833087))) (.lf 31419818 34539550))) (.spC (.spT (.spC (.spT (.lf 17003114 18691038) (.lf 19875786 21796630)) (.spT (.lf 16908978 18597129) (.lf 19856414 21777258))) (.lf 31458743 34439574)) (.spT (.spC (.spT (.lf 16900693 18564743) (.lf 19846686 21743313)) (.spT (.lf 16961671 18529153) (.lf 19827342 21704626))) (.lf 31412684 34367747)))) (.spC (.spC (.spT (.spC (.spT (.lf 16945188 18505696) (.lf 19808073 21678083)) (.spT (.lf 16928672 18479829) (.lf 19788767 21649124))) (.lf 31351569 34268302)) (.spT (.spC (.spT (.lf 16912124 18456168) (.lf 19769423 21622364)) (.spT (.lf 16912124 18427265) (.lf 19769423 21593462))) (.lf 31290396 34168749))) (.spC (.spT (.spC (.spT (.lf 16887350 18395250) (.lf 19740464 21556808)) (.spT (.lf 16870891 18369471) (.lf 19721224 21527948))) (.lf 31244560 34084814)) (.spT (.spC (.spT (.lf 16862625 18344056) (.lf 19711562 21500986)) (.spT (.lf 16846190 18318315) (.lf 19692350 21472168))) (.lf 31198814 34001044)))))) = true) :=
  ⟨c4_B5_sub_90, c4_B5_sub_91, c4_B5_sub_92, c4_B5_sub_93, c4_B5_sub_94, c4_B5_sub_95, c4_B5_bot_s2_0, c4_B5_sub_97⟩

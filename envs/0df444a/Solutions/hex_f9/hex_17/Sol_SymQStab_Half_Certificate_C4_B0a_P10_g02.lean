-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P10_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:07:18.09964+00:00
-- url     : https://prove2.me/submissions/94018b3f-539a-48d1-b77c-505108a2feae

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

private theorem c4_B0a_sub_151_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58157798 58157798) (.lf 62712968 63444536)) (.spT (.lf 58072890 58072890) (.lf 62621193 63352761))) (.spC (.lf 82168593 83213605) (.lf 82168593 83213605))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_151_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57990187 57990187) (.lf 62529492 63261480)) (.spT (.lf 57909639 57909639) (.lf 62468458 63200446))) (.spC (.lf 81827101 83012849) (.lf 81827101 83012849))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_151_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57831201 57831201) (.lf 62395726 63109279)) (.spT (.lf 57754828 57754828) (.lf 62304148 63048227))) (.spC (.spT (.lf 77492740 77492740) (.lf 81848189 82953496)) (.spT (.lf 77413923 77413923) (.lf 81768298 82873605)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_151_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57680476 57680476) (.lf 67509024 67509024)) (.spT (.lf 57608103 57608103) (.lf 67435869 67435869))) (.spC (.spT (.lf 77337572 77337572) (.lf 81669438 82814032)) (.spT (.lf 77263635 77263635) (.lf 81589605 82694283)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_151_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57537669 57537669) (.lf 67364866 67364866)) (.spT (.lf 57469134 57469134) (.lf 67295970 67295970))) (.spC (.lf 81449821 82528678) (.spT (.lf 77122807 77122807) (.lf 81449821 82568448)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_151_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57402458 57402458) (.lf 67229139 67229139)) (.spT (.lf 57337605 57337605) (.lf 67164331 67164331))) (.spC (.spT (.lf 77055820 77055820) (.lf 81391049 82509393)) (.spT (.lf 76991057 76991057) (.lf 81311527 82469632)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_151_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57274538 57274538) (.lf 67101505 67101505)) (.spT (.lf 57213221 57213221) (.lf 67040623 67040623))) (.spC (.spT (.lf 76928473 76928473) (.lf 81272017 82429695)) (.spT (.lf 76868026 76868026) (.lf 81192650 82350328)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_151_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57153620 57153620) (.lf 66981647 66981647)) (.spT (.lf 57095703 57095703) (.lf 66924538 66924538))) (.spC (.spT (.lf 76809673 76809673) (.lf 81153025 82310382)) (.spT (.lf 76753374 76753374) (.lf 81073774 82231131)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_151 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58157798 58157798) (.lf 62712968 63444536)) (.spT (.lf 58072890 58072890) (.lf 62621193 63352761))) (.spC (.lf 82168593 83213605) (.lf 82168593 83213605))) (.spT (.spC (.spT (.lf 57990187 57990187) (.lf 62529492 63261480)) (.spT (.lf 57909639 57909639) (.lf 62468458 63200446))) (.spC (.lf 81827101 83012849) (.lf 81827101 83012849)))) (.spC (.spT (.spC (.spT (.lf 57831201 57831201) (.lf 62395726 63109279)) (.spT (.lf 57754828 57754828) (.lf 62304148 63048227))) (.spC (.spT (.lf 77492740 77492740) (.lf 81848189 82953496)) (.spT (.lf 77413923 77413923) (.lf 81768298 82873605)))) (.spT (.spC (.spT (.lf 57680476 57680476) (.lf 67509024 67509024)) (.spT (.lf 57608103 57608103) (.lf 67435869 67435869))) (.spC (.spT (.lf 77337572 77337572) (.lf 81669438 82814032)) (.spT (.lf 77263635 77263635) (.lf 81589605 82694283)))))) (.spC (.spC (.spT (.spC (.spT (.lf 57537669 57537669) (.lf 67364866 67364866)) (.spT (.lf 57469134 57469134) (.lf 67295970 67295970))) (.spC (.lf 81449821 82528678) (.spT (.lf 77122807 77122807) (.lf 81449821 82568448)))) (.spT (.spC (.spT (.lf 57402458 57402458) (.lf 67229139 67229139)) (.spT (.lf 57337605 57337605) (.lf 67164331 67164331))) (.spC (.spT (.lf 77055820 77055820) (.lf 81391049 82509393)) (.spT (.lf 76991057 76991057) (.lf 81311527 82469632))))) (.spC (.spT (.spC (.spT (.lf 57274538 57274538) (.lf 67101505 67101505)) (.spT (.lf 57213221 57213221) (.lf 67040623 67040623))) (.spC (.spT (.lf 76928473 76928473) (.lf 81272017 82429695)) (.spT (.lf 76868026 76868026) (.lf 81192650 82350328)))) (.spT (.spC (.spT (.lf 57153620 57153620) (.lf 66981647 66981647)) (.spT (.lf 57095703 57095703) (.lf 66924538 66924538))) (.spC (.spT (.lf 76809673 76809673) (.lf 81153025 82310382)) (.spT (.lf 76753374 76753374) (.lf 81073774 82231131))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) c4_B0a_sub_151_p0 c4_B0a_sub_151_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) c4_B0a_sub_151_p2 c4_B0a_sub_151_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) c4_B0a_sub_151_p4 c4_B0a_sub_151_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) c4_B0a_sub_151_p6 c4_B0a_sub_151_p7)))

private theorem c4_B0a_sub_152_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57039435 57039435) (.lf 66869262 66869262)) (.spT (.lf 56984786 56984786) (.lf 66815783 66815783))) (.spC (.spT (.lf 76699089 76699089) (.lf 81035045 82192389)) (.spT (.lf 76646781 76646781) (.lf 80955909 82113254)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_152_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56931724 56931724) (.lf 66764067 66764067)) (.spT (.lf 56880220 56880220) (.lf 66714081 66714081))) (.spC (.spT (.lf 76596410 76596410) (.lf 80916457 82073482)) (.spT (.lf 76547942 76547942) (.lf 80876947 82033972)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_152_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56830245 56830245) (.lf 66665793 66665793)) (.spT (.lf 56781770 56781770) (.lf 66619171 66619171))) (.spC (.spT (.lf 76501341 76501341) (.lf 80837418 82014595)) (.spT (.lf 76456571 76456571) (.lf 80758513 81935691)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_152_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56734768 56734768) (.lf 66574184 66574184)) (.spT (.lf 56689211 56689211) (.lf 66530804 66530804))) (.spC (.spT (.lf 76413601 76413601) (.lf 80719100 81896045)) (.spT (.lf 76372397 76372397) (.lf 80679686 81856631)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_152_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56645074 56645074) (.lf 66489001 66489001)) (.spT (.lf 56602332 56602332) (.lf 66448746 66448746))) (.spC (.spT (.lf 76332927 76332927) (.lf 80640541 81831254)) (.spT (.lf 76295160 76295160) (.lf 80601185 81791898)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_152_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56560958 56560958) (.lf 66410013 66410013)) (.spT (.lf 56520929 56520929) (.lf 66372774 66372774))) (.spC (.spT (.lf 76259067 76259067) (.lf 80582096 81772732)) (.spT (.lf 76224618 76224618) (.lf 80542710 81733347)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_152_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56482222 56482222) (.lf 66337003 66337003)) (.spT (.lf 56444814 56444814) (.lf 66302676 66302676))) (.spC (.spT (.lf 76191785 76191785) (.lf 80503441 81693865)) (.spT (.lf 76160539 76160539) (.lf 80464094 81654518)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_152_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56408682 56408682) (.lf 66269767 66269767)) (.spT (.lf 56373804 56373804) (.lf 66238253 66238253))) (.spC (.spT (.lf 76130853 76130853) (.lf 80464171 81654383)) (.spT (.lf 76102702 76102702) (.lf 80424862 81615075)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_152 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57039435 57039435) (.lf 66869262 66869262)) (.spT (.lf 56984786 56984786) (.lf 66815783 66815783))) (.spC (.spT (.lf 76699089 76699089) (.lf 81035045 82192389)) (.spT (.lf 76646781 76646781) (.lf 80955909 82113254)))) (.spT (.spC (.spT (.lf 56931724 56931724) (.lf 66764067 66764067)) (.spT (.lf 56880220 56880220) (.lf 66714081 66714081))) (.spC (.spT (.lf 76596410 76596410) (.lf 80916457 82073482)) (.spT (.lf 76547942 76547942) (.lf 80876947 82033972))))) (.spC (.spT (.spC (.spT (.lf 56830245 56830245) (.lf 66665793 66665793)) (.spT (.lf 56781770 56781770) (.lf 66619171 66619171))) (.spC (.spT (.lf 76501341 76501341) (.lf 80837418 82014595)) (.spT (.lf 76456571 76456571) (.lf 80758513 81935691)))) (.spT (.spC (.spT (.lf 56734768 56734768) (.lf 66574184 66574184)) (.spT (.lf 56689211 56689211) (.lf 66530804 66530804))) (.spC (.spT (.lf 76413601 76413601) (.lf 80719100 81896045)) (.spT (.lf 76372397 76372397) (.lf 80679686 81856631)))))) (.spC (.spC (.spT (.spC (.spT (.lf 56645074 56645074) (.lf 66489001 66489001)) (.spT (.lf 56602332 56602332) (.lf 66448746 66448746))) (.spC (.spT (.lf 76332927 76332927) (.lf 80640541 81831254)) (.spT (.lf 76295160 76295160) (.lf 80601185 81791898)))) (.spT (.spC (.spT (.lf 56560958 56560958) (.lf 66410013 66410013)) (.spT (.lf 56520929 56520929) (.lf 66372774 66372774))) (.spC (.spT (.lf 76259067 76259067) (.lf 80582096 81772732)) (.spT (.lf 76224618 76224618) (.lf 80542710 81733347))))) (.spC (.spT (.spC (.spT (.lf 56482222 56482222) (.lf 66337003 66337003)) (.spT (.lf 56444814 56444814) (.lf 66302676 66302676))) (.spC (.spT (.lf 76191785 76191785) (.lf 80503441 81693865)) (.spT (.lf 76160539 76160539) (.lf 80464094 81654518)))) (.spT (.spC (.spT (.lf 56408682 56408682) (.lf 66269767 66269767)) (.spT (.lf 56373804 56373804) (.lf 66238253 66238253))) (.spC (.spT (.lf 76130853 76130853) (.lf 80464171 81654383)) (.spT (.lf 76102702 76102702) (.lf 80424862 81615075))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) c4_B0a_sub_152_p0 c4_B0a_sub_152_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) c4_B0a_sub_152_p2 c4_B0a_sub_152_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) c4_B0a_sub_152_p4 c4_B0a_sub_152_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) c4_B0a_sub_152_p6 c4_B0a_sub_152_p7)))

private theorem c4_B0a_sub_153_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56340159 56340159) (.lf 66208109 66208109)) (.spT (.lf 56307727 56307727) (.lf 66179312 66179312))) (.spC (.spT (.lf 76076058 76076058) (.lf 80390267 81579338)) (.spT (.lf 76050898 76050898) (.lf 80390267 81579338)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_153_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56276486 56276486) (.lf 66151842 66151842)) (.spT (.lf 56246419 56246419) (.lf 66125674 66125674))) (.spC (.spT (.lf 76027197 76027197) (.lf 80351033 81539892)) (.spT (.lf 76004930 76004930) (.lf 80351033 81539892)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_153_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56217504 56217504) (.lf 66100789 66100789)) (.spT (.lf 56189724 56189724) (.lf 66077166 66077166))) (.spC (.spT (.lf 75984075 75984075) (.lf 80311819 81520684)) (.spT (.lf 75964608 75964608) (.lf 80311819 81481469)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_153_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56163060 56163060) (.lf 66054784 66054784)) (.spT (.lf 56137494 56137494) (.lf 66033624 66033624))) (.spC (.spT (.lf 75946508 75946508) (.lf 80272604 81481354)) (.spT (.lf 75929753 75929753) (.lf 80272604 81442158)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_153_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56113009 56113009) (.lf 66013665 66013665)) (.spT (.lf 56089588 56089588) (.lf 65994891 65994891))) (.spC (.spT (.lf 75914322 75914322) (.lf 80272680 81442139)) (.spT (.lf 75900194 75900194) (.lf 80272680 81442139)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_153_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56067214 56067214) (.lf 65977281 65977281)) (.spT (.lf 56045871 56045871) (.lf 65960819 65960819))) (.spC (.spT (.lf 75887349 75887349) (.lf 80233504 81407733)) (.spT (.lf 75875767 75875767) (.lf 80233504 81407733)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_153_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56025543 56025543) (.lf 65945487 65945487)) (.spT (.lf 56006215 56006215) (.lf 65931267 65931267))) (.spC (.spT (.lf 75865430 75865430) (.lf 80253433 81407599)) (.spT (.lf 75856319 75856319) (.lf 80214208 81368374)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_153_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55987871 55987871) (.lf 65918143 65918143)) (.spT (.lf 55970497 55970497) (.lf 65906098 65906098))) (.spC (.spT (.lf 75848414 75848414) (.lf 80214266 81368326)) (.spT (.lf 75841700 75841700) (.lf 80214266 81368326)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_153 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56340159 56340159) (.lf 66208109 66208109)) (.spT (.lf 56307727 56307727) (.lf 66179312 66179312))) (.spC (.spT (.lf 76076058 76076058) (.lf 80390267 81579338)) (.spT (.lf 76050898 76050898) (.lf 80390267 81579338)))) (.spT (.spC (.spT (.lf 56276486 56276486) (.lf 66151842 66151842)) (.spT (.lf 56246419 56246419) (.lf 66125674 66125674))) (.spC (.spT (.lf 76027197 76027197) (.lf 80351033 81539892)) (.spT (.lf 76004930 76004930) (.lf 80351033 81539892))))) (.spC (.spT (.spC (.spT (.lf 56217504 56217504) (.lf 66100789 66100789)) (.spT (.lf 56189724 56189724) (.lf 66077166 66077166))) (.spC (.spT (.lf 75984075 75984075) (.lf 80311819 81520684)) (.spT (.lf 75964608 75964608) (.lf 80311819 81481469)))) (.spT (.spC (.spT (.lf 56163060 56163060) (.lf 66054784 66054784)) (.spT (.lf 56137494 56137494) (.lf 66033624 66033624))) (.spC (.spT (.lf 75946508 75946508) (.lf 80272604 81481354)) (.spT (.lf 75929753 75929753) (.lf 80272604 81442158)))))) (.spC (.spC (.spT (.spC (.spT (.lf 56113009 56113009) (.lf 66013665 66013665)) (.spT (.lf 56089588 56089588) (.lf 65994891 65994891))) (.spC (.spT (.lf 75914322 75914322) (.lf 80272680 81442139)) (.spT (.lf 75900194 75900194) (.lf 80272680 81442139)))) (.spT (.spC (.spT (.lf 56067214 56067214) (.lf 65977281 65977281)) (.spT (.lf 56045871 56045871) (.lf 65960819 65960819))) (.spC (.spT (.lf 75887349 75887349) (.lf 80233504 81407733)) (.spT (.lf 75875767 75875767) (.lf 80233504 81407733))))) (.spC (.spT (.spC (.spT (.lf 56025543 56025543) (.lf 65945487 65945487)) (.spT (.lf 56006215 56006215) (.lf 65931267 65931267))) (.spC (.spT (.lf 75865430 75865430) (.lf 80253433 81407599)) (.spT (.lf 75856319 75856319) (.lf 80214208 81368374)))) (.spT (.spC (.spT (.lf 55987871 55987871) (.lf 65918143 65918143)) (.spT (.lf 55970497 55970497) (.lf 65906098 65906098))) (.spC (.spT (.lf 75848414 75848414) (.lf 80214266 81368326)) (.spT (.lf 75841700 75841700) (.lf 80214266 81368326))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) c4_B0a_sub_153_p0 c4_B0a_sub_153_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) c4_B0a_sub_153_p2 c4_B0a_sub_153_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) c4_B0a_sub_153_p4 c4_B0a_sub_153_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) c4_B0a_sub_153_p6 c4_B0a_sub_153_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58157798 58157798) (.lf 62712968 63444536)) (.spT (.lf 58072890 58072890) (.lf 62621193 63352761))) (.spC (.lf 82168593 83213605) (.lf 82168593 83213605))) (.spT (.spC (.spT (.lf 57990187 57990187) (.lf 62529492 63261480)) (.spT (.lf 57909639 57909639) (.lf 62468458 63200446))) (.spC (.lf 81827101 83012849) (.lf 81827101 83012849)))) (.spC (.spT (.spC (.spT (.lf 57831201 57831201) (.lf 62395726 63109279)) (.spT (.lf 57754828 57754828) (.lf 62304148 63048227))) (.spC (.spT (.lf 77492740 77492740) (.lf 81848189 82953496)) (.spT (.lf 77413923 77413923) (.lf 81768298 82873605)))) (.spT (.spC (.spT (.lf 57680476 57680476) (.lf 67509024 67509024)) (.spT (.lf 57608103 57608103) (.lf 67435869 67435869))) (.spC (.spT (.lf 77337572 77337572) (.lf 81669438 82814032)) (.spT (.lf 77263635 77263635) (.lf 81589605 82694283)))))) (.spC (.spC (.spT (.spC (.spT (.lf 57537669 57537669) (.lf 67364866 67364866)) (.spT (.lf 57469134 57469134) (.lf 67295970 67295970))) (.spC (.lf 81449821 82528678) (.spT (.lf 77122807 77122807) (.lf 81449821 82568448)))) (.spT (.spC (.spT (.lf 57402458 57402458) (.lf 67229139 67229139)) (.spT (.lf 57337605 57337605) (.lf 67164331 67164331))) (.spC (.spT (.lf 77055820 77055820) (.lf 81391049 82509393)) (.spT (.lf 76991057 76991057) (.lf 81311527 82469632))))) (.spC (.spT (.spC (.spT (.lf 57274538 57274538) (.lf 67101505 67101505)) (.spT (.lf 57213221 57213221) (.lf 67040623 67040623))) (.spC (.spT (.lf 76928473 76928473) (.lf 81272017 82429695)) (.spT (.lf 76868026 76868026) (.lf 81192650 82350328)))) (.spT (.spC (.spT (.lf 57153620 57153620) (.lf 66981647 66981647)) (.spT (.lf 57095703 57095703) (.lf 66924538 66924538))) (.spC (.spT (.lf 76809673 76809673) (.lf 81153025 82310382)) (.spT (.lf 76753374 76753374) (.lf 81073774 82231131))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57039435 57039435) (.lf 66869262 66869262)) (.spT (.lf 56984786 56984786) (.lf 66815783 66815783))) (.spC (.spT (.lf 76699089 76699089) (.lf 81035045 82192389)) (.spT (.lf 76646781 76646781) (.lf 80955909 82113254)))) (.spT (.spC (.spT (.lf 56931724 56931724) (.lf 66764067 66764067)) (.spT (.lf 56880220 56880220) (.lf 66714081 66714081))) (.spC (.spT (.lf 76596410 76596410) (.lf 80916457 82073482)) (.spT (.lf 76547942 76547942) (.lf 80876947 82033972))))) (.spC (.spT (.spC (.spT (.lf 56830245 56830245) (.lf 66665793 66665793)) (.spT (.lf 56781770 56781770) (.lf 66619171 66619171))) (.spC (.spT (.lf 76501341 76501341) (.lf 80837418 82014595)) (.spT (.lf 76456571 76456571) (.lf 80758513 81935691)))) (.spT (.spC (.spT (.lf 56734768 56734768) (.lf 66574184 66574184)) (.spT (.lf 56689211 56689211) (.lf 66530804 66530804))) (.spC (.spT (.lf 76413601 76413601) (.lf 80719100 81896045)) (.spT (.lf 76372397 76372397) (.lf 80679686 81856631)))))) (.spC (.spC (.spT (.spC (.spT (.lf 56645074 56645074) (.lf 66489001 66489001)) (.spT (.lf 56602332 56602332) (.lf 66448746 66448746))) (.spC (.spT (.lf 76332927 76332927) (.lf 80640541 81831254)) (.spT (.lf 76295160 76295160) (.lf 80601185 81791898)))) (.spT (.spC (.spT (.lf 56560958 56560958) (.lf 66410013 66410013)) (.spT (.lf 56520929 56520929) (.lf 66372774 66372774))) (.spC (.spT (.lf 76259067 76259067) (.lf 80582096 81772732)) (.spT (.lf 76224618 76224618) (.lf 80542710 81733347))))) (.spC (.spT (.spC (.spT (.lf 56482222 56482222) (.lf 66337003 66337003)) (.spT (.lf 56444814 56444814) (.lf 66302676 66302676))) (.spC (.spT (.lf 76191785 76191785) (.lf 80503441 81693865)) (.spT (.lf 76160539 76160539) (.lf 80464094 81654518)))) (.spT (.spC (.spT (.lf 56408682 56408682) (.lf 66269767 66269767)) (.spT (.lf 56373804 56373804) (.lf 66238253 66238253))) (.spC (.spT (.lf 76130853 76130853) (.lf 80464171 81654383)) (.spT (.lf 76102702 76102702) (.lf 80424862 81615075))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56340159 56340159) (.lf 66208109 66208109)) (.spT (.lf 56307727 56307727) (.lf 66179312 66179312))) (.spC (.spT (.lf 76076058 76076058) (.lf 80390267 81579338)) (.spT (.lf 76050898 76050898) (.lf 80390267 81579338)))) (.spT (.spC (.spT (.lf 56276486 56276486) (.lf 66151842 66151842)) (.spT (.lf 56246419 56246419) (.lf 66125674 66125674))) (.spC (.spT (.lf 76027197 76027197) (.lf 80351033 81539892)) (.spT (.lf 76004930 76004930) (.lf 80351033 81539892))))) (.spC (.spT (.spC (.spT (.lf 56217504 56217504) (.lf 66100789 66100789)) (.spT (.lf 56189724 56189724) (.lf 66077166 66077166))) (.spC (.spT (.lf 75984075 75984075) (.lf 80311819 81520684)) (.spT (.lf 75964608 75964608) (.lf 80311819 81481469)))) (.spT (.spC (.spT (.lf 56163060 56163060) (.lf 66054784 66054784)) (.spT (.lf 56137494 56137494) (.lf 66033624 66033624))) (.spC (.spT (.lf 75946508 75946508) (.lf 80272604 81481354)) (.spT (.lf 75929753 75929753) (.lf 80272604 81442158)))))) (.spC (.spC (.spT (.spC (.spT (.lf 56113009 56113009) (.lf 66013665 66013665)) (.spT (.lf 56089588 56089588) (.lf 65994891 65994891))) (.spC (.spT (.lf 75914322 75914322) (.lf 80272680 81442139)) (.spT (.lf 75900194 75900194) (.lf 80272680 81442139)))) (.spT (.spC (.spT (.lf 56067214 56067214) (.lf 65977281 65977281)) (.spT (.lf 56045871 56045871) (.lf 65960819 65960819))) (.spC (.spT (.lf 75887349 75887349) (.lf 80233504 81407733)) (.spT (.lf 75875767 75875767) (.lf 80233504 81407733))))) (.spC (.spT (.spC (.spT (.lf 56025543 56025543) (.lf 65945487 65945487)) (.spT (.lf 56006215 56006215) (.lf 65931267 65931267))) (.spC (.spT (.lf 75865430 75865430) (.lf 80253433 81407599)) (.spT (.lf 75856319 75856319) (.lf 80214208 81368374)))) (.spT (.spC (.spT (.lf 55987871 55987871) (.lf 65918143 65918143)) (.spT (.lf 55970497 55970497) (.lf 65906098 65906098))) (.spC (.spT (.lf 75848414 75848414) (.lf 80214266 81368326)) (.spT (.lf 75841700 75841700) (.lf 80214266 81368326))))))) = true) :=
  ⟨c4_B0a_sub_151, c4_B0a_sub_152, c4_B0a_sub_153⟩

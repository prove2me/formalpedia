-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:21:15.268864+00:00
-- url     : https://prove2.me/submissions/a6625942-9c33-43bf-9b2d-966d886b4c4c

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_64_p0 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52437406 81257848) (.lf 60468360 94012893)) (.spT (.lf 52411802 80850718) (.lf 60438835 93599535))) (.spC (.spT (.lf 52386198 80502467) (.lf 60409309 93245055)) (.spT (.lf 52150224 80148506) (.lf 60409309 92891094)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_64_p1 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52150323 80031818) (.lf 60409424 92538456)) (.spT (.lf 52099445 79690403) (.lf 60350488 92184840))) (.spC (.spT (.lf 52099445 79159979) (.lf 60350488 91890160)) (.spT (.lf 52150323 79088841) (.lf 60409424 91595480)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_64_p2 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52150224 78795969) (.lf 60409309 91302584)) (.spT (.lf 52150224 78501002) (.lf 60409309 91007616))) (.spC (.spT (.lf 52150224 78235012) (.lf 60409309 90741627)) (.spT (.lf 52201152 77957328) (.lf 60468302 90476156)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_64_p3 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52201152 77957443) (.lf 60468302 90240067)) (.spT (.lf 52133912 77591026) (.lf 60527354 90003863))) (.spC (.spT (.lf 52252129 77354591) (.lf 60527354 89767427)) (.spT (.lf 52184874 77105791) (.lf 60586520 89530761)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_64_p4 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52208794 76894397) (.lf 60614292 89325062)) (.spT (.lf 52285309 76787461) (.lf 60703125 89117783))) (.spC (.spT (.lf 52310864 76603593) (.lf 60732795 88939942)) (.spT (.lf 52387529 76407498) (.lf 60821802 88761927)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_64_p5 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52413134 76193543) (.lf 60851530 88554010)) (.spT (.lf 52430436 76026792) (.lf 60940711 88405374))) (.spC (.spT (.lf 52515603 75842204) (.lf 60970496 88226837)) (.spT (.lf 52592568 75764600) (.lf 61059852 88048125)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_64_p6 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52583693 75574248) (.lf 61118845 87929327)) (.spT (.lf 52601022 75466544) (.lf 61208462 87779965))) (.spC (.spT (.lf 52678187 75298709) (.lf 61298254 87630194)) (.spT (.lf 52755428 75160788) (.lf 61388134 87510354)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_64_p7 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52806771 75028928) (.lf 61447879 87390513)) (.spT (.lf 52884162 74890737) (.lf 61537934 87270439))) (.spC (.spT (.lf 52961731 74872608) (.lf 61628196 87150100)) (.spT (.lf 53065273 74728120) (.lf 61748681 87029615)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_64 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 52437406 81257848) (.lf 60468360 94012893)) (.spT (.lf 52411802 80850718) (.lf 60438835 93599535))) (.spC (.spT (.lf 52386198 80502467) (.lf 60409309 93245055)) (.spT (.lf 52150224 80148506) (.lf 60409309 92891094)))) (.spC (.spC (.spT (.lf 52150323 80031818) (.lf 60409424 92538456)) (.spT (.lf 52099445 79690403) (.lf 60350488 92184840))) (.spC (.spT (.lf 52099445 79159979) (.lf 60350488 91890160)) (.spT (.lf 52150323 79088841) (.lf 60409424 91595480))))) (.spC (.spC (.spC (.spT (.lf 52150224 78795969) (.lf 60409309 91302584)) (.spT (.lf 52150224 78501002) (.lf 60409309 91007616))) (.spC (.spT (.lf 52150224 78235012) (.lf 60409309 90741627)) (.spT (.lf 52201152 77957328) (.lf 60468302 90476156)))) (.spC (.spC (.spT (.lf 52201152 77957443) (.lf 60468302 90240067)) (.spT (.lf 52133912 77591026) (.lf 60527354 90003863))) (.spC (.spT (.lf 52252129 77354591) (.lf 60527354 89767427)) (.spT (.lf 52184874 77105791) (.lf 60586520 89530761)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52208794 76894397) (.lf 60614292 89325062)) (.spT (.lf 52285309 76787461) (.lf 60703125 89117783))) (.spC (.spT (.lf 52310864 76603593) (.lf 60732795 88939942)) (.spT (.lf 52387529 76407498) (.lf 60821802 88761927)))) (.spC (.spC (.spT (.lf 52413134 76193543) (.lf 60851530 88554010)) (.spT (.lf 52430436 76026792) (.lf 60940711 88405374))) (.spC (.spT (.lf 52515603 75842204) (.lf 60970496 88226837)) (.spT (.lf 52592568 75764600) (.lf 61059852 88048125))))) (.spC (.spC (.spC (.spT (.lf 52583693 75574248) (.lf 61118845 87929327)) (.spT (.lf 52601022 75466544) (.lf 61208462 87779965))) (.spC (.spT (.lf 52678187 75298709) (.lf 61298254 87630194)) (.spT (.lf 52755428 75160788) (.lf 61388134 87510354)))) (.spC (.spC (.spT (.lf 52806771 75028928) (.lf 61447879 87390513)) (.spT (.lf 52884162 74890737) (.lf 61537934 87270439))) (.spC (.spT (.lf 52961731 74872608) (.lf 61628196 87150100)) (.spT (.lf 53065273 74728120) (.lf 61748681 87029615))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B11_sub_64_p0 c4_B11_sub_64_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B11_sub_64_p2 c4_B11_sub_64_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B11_sub_64_p4 c4_B11_sub_64_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B11_sub_64_p6 c4_B11_sub_64_p7)))

private theorem c4_B11_sub_65_p0 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92970115 144425881) (.lf 109175915 170013986)) (.spT (.lf 93060906 143334721) (.lf 109282532 168947815))) (.spC (.spT (.lf 93152053 142347160) (.lf 109389567 167985340)) (.spT (.lf 93243022 142216132) (.lf 109496392 167023908)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_65_p1 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 93421764 141373840) (.lf 109706291 166229171)) (.spT (.lf 93604407 140520948) (.lf 109920771 165424873))) (.spC (.spT (.lf 93787945 139824788) (.lf 110136302 164777544)) (.spT (.lf 94063252 139104949) (.lf 110459598 164130952)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_65_p2 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94382650 138960031) (.lf 110834672 163638063)) (.spT (.lf 94225349 138345647) (.lf 111159859 163096085))) (.spC (.spT (.lf 94547567 137771423) (.lf 111539987 162606499)) (.spT (.lf 94871360 137304386) (.lf 111921974 162224513)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_65_p3 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 95195719 137273618) (.lf 112304627 161840255)) (.spT (.lf 95568305 136902749) (.lf 112744175 161565537))) (.spC (.spT (.lf 95942536 136529730) (.lf 113185665 161289094)) (.spT (.lf 96412382 136408912) (.lf 113739953 161067379)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_65 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 92970115 144425881) (.lf 109175915 170013986)) (.spT (.lf 93060906 143334721) (.lf 109282532 168947815))) (.spC (.spT (.lf 93152053 142347160) (.lf 109389567 167985340)) (.spT (.lf 93243022 142216132) (.lf 109496392 167023908)))) (.spC (.spC (.spT (.lf 93421764 141373840) (.lf 109706291 166229171)) (.spT (.lf 93604407 140520948) (.lf 109920771 165424873))) (.spC (.spT (.lf 93787945 139824788) (.lf 110136302 164777544)) (.spT (.lf 94063252 139104949) (.lf 110459598 164130952))))) (.spC (.spC (.spC (.spT (.lf 94382650 138960031) (.lf 110834672 163638063)) (.spT (.lf 94225349 138345647) (.lf 111159859 163096085))) (.spC (.spT (.lf 94547567 137771423) (.lf 111539987 162606499)) (.spT (.lf 94871360 137304386) (.lf 111921974 162224513)))) (.spC (.spC (.spT (.lf 95195719 137273618) (.lf 112304627 161840255)) (.spT (.lf 95568305 136902749) (.lf 112744175 161565537))) (.spC (.spT (.lf 95942536 136529730) (.lf 113185665 161289094)) (.spT (.lf 96412382 136408912) (.lf 113739953 161067379)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B11_sub_65_p0 c4_B11_sub_65_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B11_sub_65_p2 c4_B11_sub_65_p3))

private theorem c4_B11_sub_66_p0 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 173547029 270874665) (.lf 205685368 321492549)) (.spT (.lf 174226274 268263032) (.lf 206490399 318272425))) (.spC (.spT (.lf 175245141 265547594) (.lf 207697945 315849441)) (.spT (.lf 176447804 263983019) (.lf 209123323 313813186)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_66_p1 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 177652761 262614583) (.lf 210551421 311962572)) (.spT (.lf 179046116 261403460) (.lf 212202804 310724034))) (.spC (.spT (.lf 180622898 260348201) (.lf 214071582 309685011)) (.spT (.lf 182395448 259868136) (.lf 216172383 308844691)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_66 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 173547029 270874665) (.lf 205685368 321492549)) (.spT (.lf 174226274 268263032) (.lf 206490399 318272425))) (.spC (.spT (.lf 175245141 265547594) (.lf 207697945 315849441)) (.spT (.lf 176447804 263983019) (.lf 209123323 313813186)))) (.spC (.spC (.spT (.lf 177652761 262614583) (.lf 210551421 311962572)) (.spT (.lf 179046116 261403460) (.lf 212202804 310724034))) (.spC (.spT (.lf 180622898 260348201) (.lf 214071582 309685011)) (.spT (.lf 182395448 259868136) (.lf 216172383 308844691))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B11_sub_66_p0 c4_B11_sub_66_p1)

theorem c4_B11_sub_67 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 333393260 522415698) (.lf 395132753 622742374)) (.spT (.lf 337204884 514046533) (.lf 400577496 613408529))) (.spC (.spT (.lf 343279136 508528921) (.lf 406849346 607062747)) (.spT (.lf 348429326 504996198) (.lf 414873988 603852890)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_68 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 642414342 1016310600) (.lf 642414342 1016310600)) (.lf 761379961 1212603871)) (.spT (.lf 664720395 993800960) (.lf 787816765 1187677742))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_69 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1220910821 1956101444) (.lf 1220910821 1956101444)) (.lf 1629747931 2661765496)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 52437406 81257848) (.lf 60468360 94012893)) (.spT (.lf 52411802 80850718) (.lf 60438835 93599535))) (.spC (.spT (.lf 52386198 80502467) (.lf 60409309 93245055)) (.spT (.lf 52150224 80148506) (.lf 60409309 92891094)))) (.spC (.spC (.spT (.lf 52150323 80031818) (.lf 60409424 92538456)) (.spT (.lf 52099445 79690403) (.lf 60350488 92184840))) (.spC (.spT (.lf 52099445 79159979) (.lf 60350488 91890160)) (.spT (.lf 52150323 79088841) (.lf 60409424 91595480))))) (.spC (.spC (.spC (.spT (.lf 52150224 78795969) (.lf 60409309 91302584)) (.spT (.lf 52150224 78501002) (.lf 60409309 91007616))) (.spC (.spT (.lf 52150224 78235012) (.lf 60409309 90741627)) (.spT (.lf 52201152 77957328) (.lf 60468302 90476156)))) (.spC (.spC (.spT (.lf 52201152 77957443) (.lf 60468302 90240067)) (.spT (.lf 52133912 77591026) (.lf 60527354 90003863))) (.spC (.spT (.lf 52252129 77354591) (.lf 60527354 89767427)) (.spT (.lf 52184874 77105791) (.lf 60586520 89530761)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52208794 76894397) (.lf 60614292 89325062)) (.spT (.lf 52285309 76787461) (.lf 60703125 89117783))) (.spC (.spT (.lf 52310864 76603593) (.lf 60732795 88939942)) (.spT (.lf 52387529 76407498) (.lf 60821802 88761927)))) (.spC (.spC (.spT (.lf 52413134 76193543) (.lf 60851530 88554010)) (.spT (.lf 52430436 76026792) (.lf 60940711 88405374))) (.spC (.spT (.lf 52515603 75842204) (.lf 60970496 88226837)) (.spT (.lf 52592568 75764600) (.lf 61059852 88048125))))) (.spC (.spC (.spC (.spT (.lf 52583693 75574248) (.lf 61118845 87929327)) (.spT (.lf 52601022 75466544) (.lf 61208462 87779965))) (.spC (.spT (.lf 52678187 75298709) (.lf 61298254 87630194)) (.spT (.lf 52755428 75160788) (.lf 61388134 87510354)))) (.spC (.spC (.spT (.lf 52806771 75028928) (.lf 61447879 87390513)) (.spT (.lf 52884162 74890737) (.lf 61537934 87270439))) (.spC (.spT (.lf 52961731 74872608) (.lf 61628196 87150100)) (.spT (.lf 53065273 74728120) (.lf 61748681 87029615))))))) = true) ∧
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 92970115 144425881) (.lf 109175915 170013986)) (.spT (.lf 93060906 143334721) (.lf 109282532 168947815))) (.spC (.spT (.lf 93152053 142347160) (.lf 109389567 167985340)) (.spT (.lf 93243022 142216132) (.lf 109496392 167023908)))) (.spC (.spC (.spT (.lf 93421764 141373840) (.lf 109706291 166229171)) (.spT (.lf 93604407 140520948) (.lf 109920771 165424873))) (.spC (.spT (.lf 93787945 139824788) (.lf 110136302 164777544)) (.spT (.lf 94063252 139104949) (.lf 110459598 164130952))))) (.spC (.spC (.spC (.spT (.lf 94382650 138960031) (.lf 110834672 163638063)) (.spT (.lf 94225349 138345647) (.lf 111159859 163096085))) (.spC (.spT (.lf 94547567 137771423) (.lf 111539987 162606499)) (.spT (.lf 94871360 137304386) (.lf 111921974 162224513)))) (.spC (.spC (.spT (.lf 95195719 137273618) (.lf 112304627 161840255)) (.spT (.lf 95568305 136902749) (.lf 112744175 161565537))) (.spC (.spT (.lf 95942536 136529730) (.lf 113185665 161289094)) (.spT (.lf 96412382 136408912) (.lf 113739953 161067379)))))) = true) ∧
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 173547029 270874665) (.lf 205685368 321492549)) (.spT (.lf 174226274 268263032) (.lf 206490399 318272425))) (.spC (.spT (.lf 175245141 265547594) (.lf 207697945 315849441)) (.spT (.lf 176447804 263983019) (.lf 209123323 313813186)))) (.spC (.spC (.spT (.lf 177652761 262614583) (.lf 210551421 311962572)) (.spT (.lf 179046116 261403460) (.lf 212202804 310724034))) (.spC (.spT (.lf 180622898 260348201) (.lf 214071582 309685011)) (.spT (.lf 182395448 259868136) (.lf 216172383 308844691))))) = true) ∧
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 333393260 522415698) (.lf 395132753 622742374)) (.spT (.lf 337204884 514046533) (.lf 400577496 613408529))) (.spC (.spT (.lf 343279136 508528921) (.lf 406849346 607062747)) (.spT (.lf 348429326 504996198) (.lf 414873988 603852890)))) = true) ∧
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 642414342 1016310600) (.lf 642414342 1016310600)) (.lf 761379961 1212603871)) (.spT (.lf 664720395 993800960) (.lf 787816765 1187677742))) = true) ∧
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1220910821 1956101444) (.lf 1220910821 1956101444)) (.lf 1629747931 2661765496)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B11_sub_64, c4_B11_sub_65, c4_B11_sub_66, c4_B11_sub_67, c4_B11_sub_68, c4_B11_sub_69, c4_B11_bot_s1_2⟩

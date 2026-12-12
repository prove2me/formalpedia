-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P10_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:17.449847+00:00
-- url     : https://prove2.me/submissions/af6ee8b4-67b1-4a98-959d-8fe253dbbbff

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_165_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40854605 40854605) (.lf 51584234 51584234)) (.spT (.lf 40855105 40855105) (.lf 51607847 51607847))) (.spC (.spT (.lf 40857120 40857120) (.lf 51633188 51633188)) (.spT (.lf 40860625 40860625) (.lf 51660230 51660230)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_165_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40865597 40865597) (.lf 51688947 51688947)) (.spT (.lf 40872014 40872014) (.lf 51719318 51719318))) (.spC (.spT (.lf 40879853 40879853) (.lf 51751317 51751317)) (.spT (.lf 40889094 40889094) (.lf 51784924 51784924)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_165_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40899716 40899716) (.lf 51820116 51820116)) (.spT (.lf 40911699 40911699) (.lf 51856874 51856874))) (.spC (.spT (.lf 40925026 40925026) (.lf 51895176 51895176)) (.spT (.lf 40939677 40939677) (.lf 51935003 51935003)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_165_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40955634 40955634) (.lf 51976338 51976338)) (.spT (.lf 40972881 40972881) (.lf 52019161 52019161))) (.spC (.spT (.lf 40991401 40991401) (.lf 52063456 52063456)) (.spT (.lf 41011179 41011179) (.lf 52109206 52109206)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_165_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41032198 41032198) (.lf 52156395 52156395)) (.spT (.lf 41054443 41054443) (.lf 52205008 52205008))) (.spC (.spT (.lf 41077901 41077901) (.lf 52255029 52255029)) (.spT (.lf 41102557 41102557) (.lf 52306443 52306443)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_165_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41128399 41128399) (.lf 52359239 52359239)) (.spT (.lf 41155412 41155412) (.lf 52413400 52413400))) (.spC (.spT (.lf 41183585 41183585) (.lf 52468916 52468916)) (.spT (.lf 41212905 41212905) (.lf 52525774 52525774)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_165_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41243361 41243361) (.lf 52583961 52583961)) (.spT (.lf 41274941 41274941) (.lf 52643466 52643466))) (.spC (.spT (.lf 41307635 41307635) (.lf 52704279 52704279)) (.spT (.lf 41341433 41341433) (.lf 52766388 52766388)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_165_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41376323 41376323) (.lf 52829784 52829784)) (.spT (.lf 41412296 41412296) (.lf 52894457 52894457))) (.spC (.spT (.lf 41449344 41449344) (.lf 52960397 52960397)) (.spT (.lf 41487457 41487457) (.lf 53027596 53027596)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_165 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40854605 40854605) (.lf 51584234 51584234)) (.spT (.lf 40855105 40855105) (.lf 51607847 51607847))) (.spC (.spT (.lf 40857120 40857120) (.lf 51633188 51633188)) (.spT (.lf 40860625 40860625) (.lf 51660230 51660230)))) (.spC (.spC (.spT (.lf 40865597 40865597) (.lf 51688947 51688947)) (.spT (.lf 40872014 40872014) (.lf 51719318 51719318))) (.spC (.spT (.lf 40879853 40879853) (.lf 51751317 51751317)) (.spT (.lf 40889094 40889094) (.lf 51784924 51784924))))) (.spC (.spC (.spC (.spT (.lf 40899716 40899716) (.lf 51820116 51820116)) (.spT (.lf 40911699 40911699) (.lf 51856874 51856874))) (.spC (.spT (.lf 40925026 40925026) (.lf 51895176 51895176)) (.spT (.lf 40939677 40939677) (.lf 51935003 51935003)))) (.spC (.spC (.spT (.lf 40955634 40955634) (.lf 51976338 51976338)) (.spT (.lf 40972881 40972881) (.lf 52019161 52019161))) (.spC (.spT (.lf 40991401 40991401) (.lf 52063456 52063456)) (.spT (.lf 41011179 41011179) (.lf 52109206 52109206)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41032198 41032198) (.lf 52156395 52156395)) (.spT (.lf 41054443 41054443) (.lf 52205008 52205008))) (.spC (.spT (.lf 41077901 41077901) (.lf 52255029 52255029)) (.spT (.lf 41102557 41102557) (.lf 52306443 52306443)))) (.spC (.spC (.spT (.lf 41128399 41128399) (.lf 52359239 52359239)) (.spT (.lf 41155412 41155412) (.lf 52413400 52413400))) (.spC (.spT (.lf 41183585 41183585) (.lf 52468916 52468916)) (.spT (.lf 41212905 41212905) (.lf 52525774 52525774))))) (.spC (.spC (.spC (.spT (.lf 41243361 41243361) (.lf 52583961 52583961)) (.spT (.lf 41274941 41274941) (.lf 52643466 52643466))) (.spC (.spT (.lf 41307635 41307635) (.lf 52704279 52704279)) (.spT (.lf 41341433 41341433) (.lf 52766388 52766388)))) (.spC (.spC (.spT (.lf 41376323 41376323) (.lf 52829784 52829784)) (.spT (.lf 41412296 41412296) (.lf 52894457 52894457))) (.spC (.spT (.lf 41449344 41449344) (.lf 52960397 52960397)) (.spT (.lf 41487457 41487457) (.lf 53027596 53027596))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B0c_sub_165_p0 c4_B0c_sub_165_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B0c_sub_165_p2 c4_B0c_sub_165_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B0c_sub_165_p4 c4_B0c_sub_165_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B0c_sub_165_p6 c4_B0c_sub_165_p7)))

private theorem c4_B0c_sub_166_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62313863 62313863) (.lf 66951787 68317771)) (.spT (.lf 62360590 62360590) (.lf 67017169 68383153))) (.lf 89189880 89189880)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62409256 62409256) (.lf 67082680 68415380)) (.spT (.lf 62459834 62459834) (.lf 67148190 68480891))) (.lf 89403831 89403831)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62512298 62512298) (.lf 67213669 68540332)) (.spT (.lf 62566622 62566622) (.lf 67279372 68606035))) (.lf 89627481 89627481)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62622782 62622782) (.lf 67345074 68665895)) (.spT (.lf 62680755 62680755) (.lf 67443869 68731758))) (.lf 89860598 89860598)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62740517 62740517) (.lf 67521318 68791744)) (.spT (.lf 62802048 62802048) (.lf 67587225 68857651))) (.lf 90102969 90102969)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62865325 62865325) (.lf 67653292 68934863)) (.spT (.lf 62930330 62930330) (.lf 67719360 69000931))) (.lf 90354396 90354396)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62997041 62997041) (.lf 67818656 69061225)) (.spT (.lf 63065441 63065441) (.lf 67918048 69160617))) (.lf 90614698 90614698)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63135511 63135511) (.lf 68017684 69231760)) (.spT (.lf 63207234 63207234) (.lf 68084107 69298183))) (.lf 90883708 90883708)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p8 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63280593 63280593) (.lf 68182707 69384509)) (.spT (.lf 63355572 63355572) (.lf 68249356 69451159))) (.lf 91161273 91161273)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p9 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63432156 63432156) (.lf 68382754 69545097)) (.spT (.lf 63510330 63510330) (.lf 68449599 69645365))) (.lf 91447251 91447251)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p10 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63590078 63590078) (.lf 68561389 69711225)) (.spT (.lf 63671389 63671389) (.lf 68661771 69811608))) (.lf 91741513 91741513)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p11 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63754248 63754248) (.lf 68762645 69906277)) (.spT (.lf 63838642 63838642) (.lf 68863322 70006954))) (.lf 92043943 92043943)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p12 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63924560 63924560) (.lf 68964439 70107171)) (.spT (.lf 64011991 64011991) (.lf 69099135 70208193))) (.lf 92354432 92354432)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p13 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64100922 64100922) (.lf 69200618 70303322)) (.spT (.lf 64191343 64191343) (.lf 69301986 70404690))) (.lf 92672885 92672885)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p14 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64283245 64283245) (.lf 69403752 70500080)) (.spT (.lf 64376617 64376617) (.lf 69505468 70601795))) (.lf 92999213 92999213)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_166_p15 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64471449 64471449) (.lf 69641320 70702970)) (.spT (.lf 64567734 64567734) (.lf 69743384 70805034))) (.lf 93333340 93333340)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_166 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62313863 62313863) (.lf 66951787 68317771)) (.spT (.lf 62360590 62360590) (.lf 67017169 68383153))) (.lf 89189880 89189880)) (.spT (.spC (.spT (.lf 62409256 62409256) (.lf 67082680 68415380)) (.spT (.lf 62459834 62459834) (.lf 67148190 68480891))) (.lf 89403831 89403831))) (.spC (.spT (.spC (.spT (.lf 62512298 62512298) (.lf 67213669 68540332)) (.spT (.lf 62566622 62566622) (.lf 67279372 68606035))) (.lf 89627481 89627481)) (.spT (.spC (.spT (.lf 62622782 62622782) (.lf 67345074 68665895)) (.spT (.lf 62680755 62680755) (.lf 67443869 68731758))) (.lf 89860598 89860598)))) (.spC (.spC (.spT (.spC (.spT (.lf 62740517 62740517) (.lf 67521318 68791744)) (.spT (.lf 62802048 62802048) (.lf 67587225 68857651))) (.lf 90102969 90102969)) (.spT (.spC (.spT (.lf 62865325 62865325) (.lf 67653292 68934863)) (.spT (.lf 62930330 62930330) (.lf 67719360 69000931))) (.lf 90354396 90354396))) (.spC (.spT (.spC (.spT (.lf 62997041 62997041) (.lf 67818656 69061225)) (.spT (.lf 63065441 63065441) (.lf 67918048 69160617))) (.lf 90614698 90614698)) (.spT (.spC (.spT (.lf 63135511 63135511) (.lf 68017684 69231760)) (.spT (.lf 63207234 63207234) (.lf 68084107 69298183))) (.lf 90883708 90883708))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 63280593 63280593) (.lf 68182707 69384509)) (.spT (.lf 63355572 63355572) (.lf 68249356 69451159))) (.lf 91161273 91161273)) (.spT (.spC (.spT (.lf 63432156 63432156) (.lf 68382754 69545097)) (.spT (.lf 63510330 63510330) (.lf 68449599 69645365))) (.lf 91447251 91447251))) (.spC (.spT (.spC (.spT (.lf 63590078 63590078) (.lf 68561389 69711225)) (.spT (.lf 63671389 63671389) (.lf 68661771 69811608))) (.lf 91741513 91741513)) (.spT (.spC (.spT (.lf 63754248 63754248) (.lf 68762645 69906277)) (.spT (.lf 63838642 63838642) (.lf 68863322 70006954))) (.lf 92043943 92043943)))) (.spC (.spC (.spT (.spC (.spT (.lf 63924560 63924560) (.lf 68964439 70107171)) (.spT (.lf 64011991 64011991) (.lf 69099135 70208193))) (.lf 92354432 92354432)) (.spT (.spC (.spT (.lf 64100922 64100922) (.lf 69200618 70303322)) (.spT (.lf 64191343 64191343) (.lf 69301986 70404690))) (.lf 92672885 92672885))) (.spC (.spT (.spC (.spT (.lf 64283245 64283245) (.lf 69403752 70500080)) (.spT (.lf 64376617 64376617) (.lf 69505468 70601795))) (.lf 92999213 92999213)) (.spT (.spC (.spT (.lf 64471449 64471449) (.lf 69641320 70702970)) (.spT (.lf 64567734 64567734) (.lf 69743384 70805034))) (.lf 93333340 93333340)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) c4_B0c_sub_166_p0 c4_B0c_sub_166_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) c4_B0c_sub_166_p2 c4_B0c_sub_166_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) c4_B0c_sub_166_p4 c4_B0c_sub_166_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) c4_B0c_sub_166_p6 c4_B0c_sub_166_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) c4_B0c_sub_166_p8 c4_B0c_sub_166_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) c4_B0c_sub_166_p10 c4_B0c_sub_166_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) c4_B0c_sub_166_p12 c4_B0c_sub_166_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) c4_B0c_sub_166_p14 c4_B0c_sub_166_p15))))

private theorem c4_B0c_sub_167_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110672197 110672197) (.lf 119851999 122769089)) (.spT (.lf 110979451 110979451) (.lf 120261849 123120389))) (.lf 162361640 166557006)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_167_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111298083 111298083) (.lf 120556464 123458696)) (.spT (.lf 111627842 111627842) (.lf 121027848 123812234))) (.lf 165758380 165758380)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_167_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111968493 111968493) (.lf 121381635 124156821)) (.spT (.lf 112319822 112319822) (.lf 121856710 124572512))) (.lf 166931020 166931020)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_167_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112681632 112681632) (.lf 122230627 124902948)) (.spT (.lf 113053741 113053741) (.lf 122648611 125261221))) (.lf 168162122 168162122)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_167_p4 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113435986 113435986) (.lf 123109937 125735427)) (.spT (.lf 113828216 113828216) (.lf 123531752 126096983))) (.lf 169449970 169449970)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_167_p5 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114230293 114230293) (.lf 124093977 126614489)) (.spT (.lf 114642094 114642094) (.lf 124518333 126978224))) (.lf 170793163 170793163)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_167_p6 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115063508 115063508) (.lf 125066283 127449159)) (.spT (.lf 115494435 115494435) (.lf 125555300 127938177))) (.lf 172190587 172190587)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_167_p7 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115934786 115934786) (.lf 126047016 128402192)) (.spT (.lf 116384483 116384483) (.lf 126540351 128895526))) (.lf 173641382 173641382)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_167 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 110672197 110672197) (.lf 119851999 122769089)) (.spT (.lf 110979451 110979451) (.lf 120261849 123120389))) (.lf 162361640 166557006)) (.spT (.spC (.spT (.lf 111298083 111298083) (.lf 120556464 123458696)) (.spT (.lf 111627842 111627842) (.lf 121027848 123812234))) (.lf 165758380 165758380))) (.spC (.spT (.spC (.spT (.lf 111968493 111968493) (.lf 121381635 124156821)) (.spT (.lf 112319822 112319822) (.lf 121856710 124572512))) (.lf 166931020 166931020)) (.spT (.spC (.spT (.lf 112681632 112681632) (.lf 122230627 124902948)) (.spT (.lf 113053741 113053741) (.lf 122648611 125261221))) (.lf 168162122 168162122)))) (.spC (.spC (.spT (.spC (.spT (.lf 113435986 113435986) (.lf 123109937 125735427)) (.spT (.lf 113828216 113828216) (.lf 123531752 126096983))) (.lf 169449970 169449970)) (.spT (.spC (.spT (.lf 114230293 114230293) (.lf 124093977 126614489)) (.spT (.lf 114642094 114642094) (.lf 124518333 126978224))) (.lf 170793163 170793163))) (.spC (.spT (.spC (.spT (.lf 115063508 115063508) (.lf 125066283 127449159)) (.spT (.lf 115494435 115494435) (.lf 125555300 127938177))) (.lf 172190587 172190587)) (.spT (.spC (.spT (.lf 115934786 115934786) (.lf 126047016 128402192)) (.spT (.lf 116384483 116384483) (.lf 126540351 128895526))) (.lf 173641382 173641382))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B0c_sub_167_p0 c4_B0c_sub_167_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B0c_sub_167_p2 c4_B0c_sub_167_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B0c_sub_167_p4 c4_B0c_sub_167_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B0c_sub_167_p6 c4_B0c_sub_167_p7)))

private theorem c4_B0c_sub_168_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 207703791 207703791) (.lf 225169738 232377567)) (.spT (.lf 209195814 209195814) (.lf 226935775 234033227))) (.spC (.lf 308565937 320372822) (.lf 309776000 321280369))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_168_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 210761568 210761568) (.lf 228716602 235696294)) (.spT (.lf 212398693 212398693) (.lf 230736670 237379684))) (.spC (.lf 314964366 325975882) (.lf 314964366 325975882))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_168_p2 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 214105256 214105256) (.lf 232685069 239178704)) (.spT (.lf 215879705 215879705) (.lf 234851173 241116796))) (.spC (.lf 320700695 331214409) (.lf 320700695 331214409))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_168_p3 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 217720826 217720826) (.lf 236947572 243137608)) (.spT (.lf 219627711 219627711) (.lf 239036238 244994200))) (.spC (.lf 327174712 336912782) (.lf 327174712 336912782))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_168 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 207703791 207703791) (.lf 225169738 232377567)) (.spT (.lf 209195814 209195814) (.lf 226935775 234033227))) (.spC (.lf 308565937 320372822) (.lf 309776000 321280369))) (.spT (.spC (.spT (.lf 210761568 210761568) (.lf 228716602 235696294)) (.spT (.lf 212398693 212398693) (.lf 230736670 237379684))) (.spC (.lf 314964366 325975882) (.lf 314964366 325975882)))) (.spC (.spT (.spC (.spT (.lf 214105256 214105256) (.lf 232685069 239178704)) (.spT (.lf 215879705 215879705) (.lf 234851173 241116796))) (.spC (.lf 320700695 331214409) (.lf 320700695 331214409))) (.spT (.spC (.spT (.lf 217720826 217720826) (.lf 236947572 243137608)) (.spT (.lf 219627711 219627711) (.lf 239036238 244994200))) (.spC (.lf 327174712 336912782) (.lf 327174712 336912782))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B0c_sub_168_p0 c4_B0c_sub_168_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B0c_sub_168_p2 c4_B0c_sub_168_p3))

private theorem c4_B0c_sub_169_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 393222332 410439701) (.lf 474578677 498575741)) (.spT (.lf 399326393 415843105) (.lf 441587718 461554333))) (.spC (.spT (.lf 556603059 588180197) (.lf 596194072 632428976)) (.lf 602073697 637132677))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_169_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 406795404 423122606) (.lf 492898966 514497815)) (.spT (.lf 415305348 430244955) (.lf 502125647 523330637))) (.spC (.spT (.lf 577627827 606090002) (.lf 618714325 652010206)) (.lf 624816044 658111925))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_169 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 393222332 410439701) (.lf 474578677 498575741)) (.spT (.lf 399326393 415843105) (.lf 441587718 461554333))) (.spC (.spT (.lf 556603059 588180197) (.lf 596194072 632428976)) (.lf 602073697 637132677))) (.spT (.spC (.spT (.lf 406795404 423122606) (.lf 492898966 514497815)) (.spT (.lf 415305348 430244955) (.lf 502125647 523330637))) (.spC (.spT (.lf 577627827 606090002) (.lf 618714325 652010206)) (.lf 624816044 658111925)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B0c_sub_169_p0 c4_B0c_sub_169_p1)

private theorem c4_B0c_sub_170_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 762513400 815987654) (.lf 762513400 815987654)) (.lf 918631445 995112569)) (.spT (.lf 794347955 842362897) (.lf 955271894 1023830318))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_170_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 1070684198 1173355581) (.lf 1146841651 1265192510)) (.spT (.lf 1115670104 1208623246) (.lf 1192532554 1299460687))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_170 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 762513400 815987654) (.lf 762513400 815987654)) (.lf 918631445 995112569)) (.spT (.lf 794347955 842362897) (.lf 955271894 1023830318))) (.spC (.spT (.lf 1070684198 1173355581) (.lf 1146841651 1265192510)) (.spT (.lf 1115670104 1208623246) (.lf 1192532554 1299460687)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0c_sub_170_p0 c4_B0c_sub_170_p1)

private theorem c4_B0c_sub_171_p0 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1361638293 1528192080) (.lf 1434483140 1615045551)) (.lf 1463058502 1637905840)) (.spC (.lf 1704215013 1961418008) (.lf 1738163519 1981787112))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_171_p1 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1947475266 2292075349) (.lf 2025063922 2338628542)) (.spC (.spT (.lf 2179143944 2615883358) (.lf 2233669896 2695575134)) (.spT (.lf 2263030024 2657826398) (.lf 2317555976 2733323870)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_171 :
    evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1361638293 1528192080) (.lf 1434483140 1615045551)) (.lf 1463058502 1637905840)) (.spC (.lf 1704215013 1961418008) (.lf 1738163519 1981787112))) (.spT (.spC (.lf 1947475266 2292075349) (.lf 2025063922 2338628542)) (.spC (.spT (.lf 2179143944 2615883358) (.lf 2233669896 2695575134)) (.spT (.lf 2263030024 2657826398) (.lf 2317555976 2733323870))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0c_sub_171_p0 c4_B0c_sub_171_p1)

theorem c4_B0c_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40854605 40854605) (.lf 51584234 51584234)) (.spT (.lf 40855105 40855105) (.lf 51607847 51607847))) (.spC (.spT (.lf 40857120 40857120) (.lf 51633188 51633188)) (.spT (.lf 40860625 40860625) (.lf 51660230 51660230)))) (.spC (.spC (.spT (.lf 40865597 40865597) (.lf 51688947 51688947)) (.spT (.lf 40872014 40872014) (.lf 51719318 51719318))) (.spC (.spT (.lf 40879853 40879853) (.lf 51751317 51751317)) (.spT (.lf 40889094 40889094) (.lf 51784924 51784924))))) (.spC (.spC (.spC (.spT (.lf 40899716 40899716) (.lf 51820116 51820116)) (.spT (.lf 40911699 40911699) (.lf 51856874 51856874))) (.spC (.spT (.lf 40925026 40925026) (.lf 51895176 51895176)) (.spT (.lf 40939677 40939677) (.lf 51935003 51935003)))) (.spC (.spC (.spT (.lf 40955634 40955634) (.lf 51976338 51976338)) (.spT (.lf 40972881 40972881) (.lf 52019161 52019161))) (.spC (.spT (.lf 40991401 40991401) (.lf 52063456 52063456)) (.spT (.lf 41011179 41011179) (.lf 52109206 52109206)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41032198 41032198) (.lf 52156395 52156395)) (.spT (.lf 41054443 41054443) (.lf 52205008 52205008))) (.spC (.spT (.lf 41077901 41077901) (.lf 52255029 52255029)) (.spT (.lf 41102557 41102557) (.lf 52306443 52306443)))) (.spC (.spC (.spT (.lf 41128399 41128399) (.lf 52359239 52359239)) (.spT (.lf 41155412 41155412) (.lf 52413400 52413400))) (.spC (.spT (.lf 41183585 41183585) (.lf 52468916 52468916)) (.spT (.lf 41212905 41212905) (.lf 52525774 52525774))))) (.spC (.spC (.spC (.spT (.lf 41243361 41243361) (.lf 52583961 52583961)) (.spT (.lf 41274941 41274941) (.lf 52643466 52643466))) (.spC (.spT (.lf 41307635 41307635) (.lf 52704279 52704279)) (.spT (.lf 41341433 41341433) (.lf 52766388 52766388)))) (.spC (.spC (.spT (.lf 41376323 41376323) (.lf 52829784 52829784)) (.spT (.lf 41412296 41412296) (.lf 52894457 52894457))) (.spC (.spT (.lf 41449344 41449344) (.lf 52960397 52960397)) (.spT (.lf 41487457 41487457) (.lf 53027596 53027596))))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62313863 62313863) (.lf 66951787 68317771)) (.spT (.lf 62360590 62360590) (.lf 67017169 68383153))) (.lf 89189880 89189880)) (.spT (.spC (.spT (.lf 62409256 62409256) (.lf 67082680 68415380)) (.spT (.lf 62459834 62459834) (.lf 67148190 68480891))) (.lf 89403831 89403831))) (.spC (.spT (.spC (.spT (.lf 62512298 62512298) (.lf 67213669 68540332)) (.spT (.lf 62566622 62566622) (.lf 67279372 68606035))) (.lf 89627481 89627481)) (.spT (.spC (.spT (.lf 62622782 62622782) (.lf 67345074 68665895)) (.spT (.lf 62680755 62680755) (.lf 67443869 68731758))) (.lf 89860598 89860598)))) (.spC (.spC (.spT (.spC (.spT (.lf 62740517 62740517) (.lf 67521318 68791744)) (.spT (.lf 62802048 62802048) (.lf 67587225 68857651))) (.lf 90102969 90102969)) (.spT (.spC (.spT (.lf 62865325 62865325) (.lf 67653292 68934863)) (.spT (.lf 62930330 62930330) (.lf 67719360 69000931))) (.lf 90354396 90354396))) (.spC (.spT (.spC (.spT (.lf 62997041 62997041) (.lf 67818656 69061225)) (.spT (.lf 63065441 63065441) (.lf 67918048 69160617))) (.lf 90614698 90614698)) (.spT (.spC (.spT (.lf 63135511 63135511) (.lf 68017684 69231760)) (.spT (.lf 63207234 63207234) (.lf 68084107 69298183))) (.lf 90883708 90883708))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 63280593 63280593) (.lf 68182707 69384509)) (.spT (.lf 63355572 63355572) (.lf 68249356 69451159))) (.lf 91161273 91161273)) (.spT (.spC (.spT (.lf 63432156 63432156) (.lf 68382754 69545097)) (.spT (.lf 63510330 63510330) (.lf 68449599 69645365))) (.lf 91447251 91447251))) (.spC (.spT (.spC (.spT (.lf 63590078 63590078) (.lf 68561389 69711225)) (.spT (.lf 63671389 63671389) (.lf 68661771 69811608))) (.lf 91741513 91741513)) (.spT (.spC (.spT (.lf 63754248 63754248) (.lf 68762645 69906277)) (.spT (.lf 63838642 63838642) (.lf 68863322 70006954))) (.lf 92043943 92043943)))) (.spC (.spC (.spT (.spC (.spT (.lf 63924560 63924560) (.lf 68964439 70107171)) (.spT (.lf 64011991 64011991) (.lf 69099135 70208193))) (.lf 92354432 92354432)) (.spT (.spC (.spT (.lf 64100922 64100922) (.lf 69200618 70303322)) (.spT (.lf 64191343 64191343) (.lf 69301986 70404690))) (.lf 92672885 92672885))) (.spC (.spT (.spC (.spT (.lf 64283245 64283245) (.lf 69403752 70500080)) (.spT (.lf 64376617 64376617) (.lf 69505468 70601795))) (.lf 92999213 92999213)) (.spT (.spC (.spT (.lf 64471449 64471449) (.lf 69641320 70702970)) (.spT (.lf 64567734 64567734) (.lf 69743384 70805034))) (.lf 93333340 93333340)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 110672197 110672197) (.lf 119851999 122769089)) (.spT (.lf 110979451 110979451) (.lf 120261849 123120389))) (.lf 162361640 166557006)) (.spT (.spC (.spT (.lf 111298083 111298083) (.lf 120556464 123458696)) (.spT (.lf 111627842 111627842) (.lf 121027848 123812234))) (.lf 165758380 165758380))) (.spC (.spT (.spC (.spT (.lf 111968493 111968493) (.lf 121381635 124156821)) (.spT (.lf 112319822 112319822) (.lf 121856710 124572512))) (.lf 166931020 166931020)) (.spT (.spC (.spT (.lf 112681632 112681632) (.lf 122230627 124902948)) (.spT (.lf 113053741 113053741) (.lf 122648611 125261221))) (.lf 168162122 168162122)))) (.spC (.spC (.spT (.spC (.spT (.lf 113435986 113435986) (.lf 123109937 125735427)) (.spT (.lf 113828216 113828216) (.lf 123531752 126096983))) (.lf 169449970 169449970)) (.spT (.spC (.spT (.lf 114230293 114230293) (.lf 124093977 126614489)) (.spT (.lf 114642094 114642094) (.lf 124518333 126978224))) (.lf 170793163 170793163))) (.spC (.spT (.spC (.spT (.lf 115063508 115063508) (.lf 125066283 127449159)) (.spT (.lf 115494435 115494435) (.lf 125555300 127938177))) (.lf 172190587 172190587)) (.spT (.spC (.spT (.lf 115934786 115934786) (.lf 126047016 128402192)) (.spT (.lf 116384483 116384483) (.lf 126540351 128895526))) (.lf 173641382 173641382))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 207703791 207703791) (.lf 225169738 232377567)) (.spT (.lf 209195814 209195814) (.lf 226935775 234033227))) (.spC (.lf 308565937 320372822) (.lf 309776000 321280369))) (.spT (.spC (.spT (.lf 210761568 210761568) (.lf 228716602 235696294)) (.spT (.lf 212398693 212398693) (.lf 230736670 237379684))) (.spC (.lf 314964366 325975882) (.lf 314964366 325975882)))) (.spC (.spT (.spC (.spT (.lf 214105256 214105256) (.lf 232685069 239178704)) (.spT (.lf 215879705 215879705) (.lf 234851173 241116796))) (.spC (.lf 320700695 331214409) (.lf 320700695 331214409))) (.spT (.spC (.spT (.lf 217720826 217720826) (.lf 236947572 243137608)) (.spT (.lf 219627711 219627711) (.lf 239036238 244994200))) (.spC (.lf 327174712 336912782) (.lf 327174712 336912782))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 393222332 410439701) (.lf 474578677 498575741)) (.spT (.lf 399326393 415843105) (.lf 441587718 461554333))) (.spC (.spT (.lf 556603059 588180197) (.lf 596194072 632428976)) (.lf 602073697 637132677))) (.spT (.spC (.spT (.lf 406795404 423122606) (.lf 492898966 514497815)) (.spT (.lf 415305348 430244955) (.lf 502125647 523330637))) (.spC (.spT (.lf 577627827 606090002) (.lf 618714325 652010206)) (.lf 624816044 658111925)))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 762513400 815987654) (.lf 762513400 815987654)) (.lf 918631445 995112569)) (.spT (.lf 794347955 842362897) (.lf 955271894 1023830318))) (.spC (.spT (.lf 1070684198 1173355581) (.lf 1146841651 1265192510)) (.spT (.lf 1115670104 1208623246) (.lf 1192532554 1299460687)))) = true) ∧
    (evalC4Tree fn4_B0c_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1361638293 1528192080) (.lf 1434483140 1615045551)) (.lf 1463058502 1637905840)) (.spC (.lf 1704215013 1961418008) (.lf 1738163519 1981787112))) (.spT (.spC (.lf 1947475266 2292075349) (.lf 2025063922 2338628542)) (.spC (.spT (.lf 2179143944 2615883358) (.lf 2233669896 2695575134)) (.spT (.lf 2263030024 2657826398) (.lf 2317555976 2733323870))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B0c_sub_165, c4_B0c_sub_166, c4_B0c_sub_167, c4_B0c_sub_168, c4_B0c_sub_169, c4_B0c_sub_170, c4_B0c_sub_171, c4_B0c_bot_s2_0⟩

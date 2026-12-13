-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:19:41.509283+00:00
-- url     : https://prove2.me/submissions/bc7512dd-8848-4cfe-8f9e-9c987d14bf38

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_87_p0 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47328315 47328315) (.lf 45931441 54549143)) (.spT (.lf 47328895 47328895) (.lf 45976318 54504266))) (.spC (.spT (.lf 47331230 47331230) (.lf 46021239 54481784)) (.spT (.lf 47335290 47335290) (.lf 46066204 54459301)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_87_p1 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47341050 47341050) (.lf 46133749 54436863)) (.spT (.lf 47348483 47348483) (.lf 46178824 54414326))) (.spC (.spT (.lf 47357564 47357564) (.lf 46223843 54391766)) (.spT (.lf 47368269 47368269) (.lf 46291620 54391766)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_87_p2 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47380574 47380574) (.lf 46359942 54368897)) (.spT (.lf 47394457 47394457) (.lf 46405238 54346249))) (.spC (.spT (.lf 47409895 47409895) (.lf 46473236 54346227)) (.spT (.lf 47426868 47426868) (.lf 46541346 54346227)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_87_p3 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47445354 47445354) (.lf 46586786 54323502)) (.spT (.lf 47465334 47465334) (.lf 46655095 54323502))) (.spC (.spT (.lf 47486789 47486789) (.lf 46723404 54323502)) (.spT (.lf 47509700 47509700) (.lf 46791913 54323502)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_87_p4 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47534049 47534049) (.lf 46858441 54322630)) (.spT (.lf 47559820 47559820) (.lf 46927148 54322630))) (.spC (.spT (.lf 47586995 47586995) (.lf 46995923 54322630)) (.spT (.lf 47615558 47615558) (.lf 47064832 54322630)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_87_p5 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47645494 47645494) (.lf 47156846 54322563)) (.spT (.lf 47676788 47676788) (.lf 47225957 54345600))) (.spC (.spT (.lf 47709425 47709425) (.lf 47295147 54345634)) (.spT (.lf 47743391 47743391) (.lf 47387610 54368750)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_87_p6 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47778673 47778673) (.lf 47456932 54368525)) (.spT (.lf 47815258 47815258) (.lf 47526517 54368525))) (.spC (.spT (.lf 47853132 47853132) (.lf 47619456 54391731)) (.spT (.lf 47892285 47892285) (.lf 47712553 54415005)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_87_p7 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47932704 47932704) (.lf 47782298 54438291)) (.spT (.lf 47974378 47974378) (.lf 47875714 54461645))) (.spC (.spT (.lf 48017296 48017296) (.lf 47945867 54461645)) (.spT (.lf 48061448 48061448) (.lf 48039649 54485091)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_87 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 47328315 47328315) (.lf 45931441 54549143)) (.spT (.lf 47328895 47328895) (.lf 45976318 54504266))) (.spC (.spT (.lf 47331230 47331230) (.lf 46021239 54481784)) (.spT (.lf 47335290 47335290) (.lf 46066204 54459301)))) (.spC (.spC (.spT (.lf 47341050 47341050) (.lf 46133749 54436863)) (.spT (.lf 47348483 47348483) (.lf 46178824 54414326))) (.spC (.spT (.lf 47357564 47357564) (.lf 46223843 54391766)) (.spT (.lf 47368269 47368269) (.lf 46291620 54391766))))) (.spC (.spC (.spC (.spT (.lf 47380574 47380574) (.lf 46359942 54368897)) (.spT (.lf 47394457 47394457) (.lf 46405238 54346249))) (.spC (.spT (.lf 47409895 47409895) (.lf 46473236 54346227)) (.spT (.lf 47426868 47426868) (.lf 46541346 54346227)))) (.spC (.spC (.spT (.lf 47445354 47445354) (.lf 46586786 54323502)) (.spT (.lf 47465334 47465334) (.lf 46655095 54323502))) (.spC (.spT (.lf 47486789 47486789) (.lf 46723404 54323502)) (.spT (.lf 47509700 47509700) (.lf 46791913 54323502)))))) (.spC (.spC (.spC (.spC (.spT (.lf 47534049 47534049) (.lf 46858441 54322630)) (.spT (.lf 47559820 47559820) (.lf 46927148 54322630))) (.spC (.spT (.lf 47586995 47586995) (.lf 46995923 54322630)) (.spT (.lf 47615558 47615558) (.lf 47064832 54322630)))) (.spC (.spC (.spT (.lf 47645494 47645494) (.lf 47156846 54322563)) (.spT (.lf 47676788 47676788) (.lf 47225957 54345600))) (.spC (.spT (.lf 47709425 47709425) (.lf 47295147 54345634)) (.spT (.lf 47743391 47743391) (.lf 47387610 54368750))))) (.spC (.spC (.spC (.spT (.lf 47778673 47778673) (.lf 47456932 54368525)) (.spT (.lf 47815258 47815258) (.lf 47526517 54368525))) (.spC (.spT (.lf 47853132 47853132) (.lf 47619456 54391731)) (.spT (.lf 47892285 47892285) (.lf 47712553 54415005)))) (.spC (.spC (.spT (.lf 47932704 47932704) (.lf 47782298 54438291)) (.spT (.lf 47974378 47974378) (.lf 47875714 54461645))) (.spC (.spT (.lf 48017296 48017296) (.lf 47945867 54461645)) (.spT (.lf 48061448 48061448) (.lf 48039649 54485091))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B6_sub_87_p0 c4_B6_sub_87_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B6_sub_87_p2 c4_B6_sub_87_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B6_sub_87_p4 c4_B6_sub_87_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B6_sub_87_p6 c4_B6_sub_87_p7)))

private theorem c4_B6_sub_88_p0 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66913961 79762319) (.lf 77863519 92536803)) (.spT (.lf 67143007 79756667) (.lf 78130044 92574878))) (.spC (.spT (.lf 67405799 79782947) (.lf 78435839 92651327)) (.spT (.lf 67669619 79809329) (.lf 78742829 92728074)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_88_p1 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67932550 79835058) (.lf 79048786 92803999)) (.spT (.lf 68198431 79900320) (.lf 79358174 92920020))) (.spC (.spT (.lf 68499210 79920872) (.lf 79708172 92997993)) (.spT (.lf 68767309 79986678) (.lf 80020141 93114982)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_88_p2 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69070589 80045336) (.lf 80373049 93231539)) (.spT (.lf 69408508 80138110) (.lf 80766264 93388825))) (.spC (.spT (.lf 69680634 80204933) (.lf 81082919 93507600)) (.spT (.lf 70021537 80577138) (.lf 81479607 93626606)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_88_p3 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70294755 80684286) (.lf 81797533 93784673)) (.spT (.lf 70639337 80820553) (.lf 82198501 93985157))) (.spC (.spT (.lf 70984527 80957257) (.lf 82600177 94186191)) (.spT (.lf 71332150 81054275) (.lf 83004683 94347994)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_88 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 66913961 79762319) (.lf 77863519 92536803)) (.spT (.lf 67143007 79756667) (.lf 78130044 92574878))) (.spC (.spT (.lf 67405799 79782947) (.lf 78435839 92651327)) (.spT (.lf 67669619 79809329) (.lf 78742829 92728074)))) (.spC (.spC (.spT (.lf 67932550 79835058) (.lf 79048786 92803999)) (.spT (.lf 68198431 79900320) (.lf 79358174 92920020))) (.spC (.spT (.lf 68499210 79920872) (.lf 79708172 92997993)) (.spT (.lf 68767309 79986678) (.lf 80020141 93114982))))) (.spC (.spC (.spC (.spT (.lf 69070589 80045336) (.lf 80373049 93231539)) (.spT (.lf 69408508 80138110) (.lf 80766264 93388825))) (.spC (.spT (.lf 69680634 80204933) (.lf 81082919 93507600)) (.spT (.lf 70021537 80577138) (.lf 81479607 93626606)))) (.spC (.spC (.spT (.lf 70294755 80684286) (.lf 81797533 93784673)) (.spT (.lf 70639337 80820553) (.lf 82198501 93985157))) (.spC (.spT (.lf 70984527 80957257) (.lf 82600177 94186191)) (.spT (.lf 71332150 81054275) (.lf 83004683 94347994)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B6_sub_88_p0 c4_B6_sub_88_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B6_sub_88_p2 c4_B6_sub_88_p3))

private theorem c4_B6_sub_89_p0 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 120395052 143201988) (.lf 141706360 168664850)) (.spT (.lf 121297068 143508364) (.lf 143097002 169221107))) (.spC (.spT (.lf 122931180 144407147) (.lf 144359551 169782849)) (.spT (.lf 123809719 144817058) (.lf 146061235 170491884)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_89_p1 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 125586469 145279674) (.lf 147477688 171203486)) (.spT (.lf 126817708 145748449) (.lf 148923547 171926416))) (.spC (.spT (.lf 127729985 146316454) (.lf 150686065 172804239)) (.spT (.lf 129110171 146918370) (.lf 152314303 173692369)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_89 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 120395052 143201988) (.lf 141706360 168664850)) (.spT (.lf 121297068 143508364) (.lf 143097002 169221107))) (.spC (.spT (.lf 122931180 144407147) (.lf 144359551 169782849)) (.spT (.lf 123809719 144817058) (.lf 146061235 170491884)))) (.spC (.spC (.spT (.lf 125586469 145279674) (.lf 147477688 171203486)) (.spT (.lf 126817708 145748449) (.lf 148923547 171926416))) (.spC (.spT (.lf 127729985 146316454) (.lf 150686065 172804239)) (.spT (.lf 129110171 146918370) (.lf 152314303 173692369))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B6_sub_89_p0 c4_B6_sub_89_p1)

theorem c4_B6_sub_90 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 226982291 270401523) (.lf 269016048 321367454)) (.spT (.lf 231906956 273022415) (.lf 274852688 324020472))) (.spC (.spT (.lf 237408254 275622223) (.lf 281372746 327280501)) (.spT (.lf 243038490 278289634) (.lf 288045617 331173009)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_91 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 440972566 526568788) (.lf 440972566 526568788)) (.lf 604295739 726639675)) (.spT (.spC (.lf 461069483 536425341) (.lf 461069483 536425341)) (.lf 634371701 742890330))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_92 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 764546784 926154461) (.lf 845459943 1025231798)) (.lf 865750981 1035377317)) (.spC (.lf 1174947760 1424366813) (.lf 1174947760 1424366813))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_93 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1465750258 1801523817) (.lf 1741361418 2152301657)) (.spT (.lf 1991290628 2487505188) (.lf 2221687891 2800187187))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 47328315 47328315) (.lf 45931441 54549143)) (.spT (.lf 47328895 47328895) (.lf 45976318 54504266))) (.spC (.spT (.lf 47331230 47331230) (.lf 46021239 54481784)) (.spT (.lf 47335290 47335290) (.lf 46066204 54459301)))) (.spC (.spC (.spT (.lf 47341050 47341050) (.lf 46133749 54436863)) (.spT (.lf 47348483 47348483) (.lf 46178824 54414326))) (.spC (.spT (.lf 47357564 47357564) (.lf 46223843 54391766)) (.spT (.lf 47368269 47368269) (.lf 46291620 54391766))))) (.spC (.spC (.spC (.spT (.lf 47380574 47380574) (.lf 46359942 54368897)) (.spT (.lf 47394457 47394457) (.lf 46405238 54346249))) (.spC (.spT (.lf 47409895 47409895) (.lf 46473236 54346227)) (.spT (.lf 47426868 47426868) (.lf 46541346 54346227)))) (.spC (.spC (.spT (.lf 47445354 47445354) (.lf 46586786 54323502)) (.spT (.lf 47465334 47465334) (.lf 46655095 54323502))) (.spC (.spT (.lf 47486789 47486789) (.lf 46723404 54323502)) (.spT (.lf 47509700 47509700) (.lf 46791913 54323502)))))) (.spC (.spC (.spC (.spC (.spT (.lf 47534049 47534049) (.lf 46858441 54322630)) (.spT (.lf 47559820 47559820) (.lf 46927148 54322630))) (.spC (.spT (.lf 47586995 47586995) (.lf 46995923 54322630)) (.spT (.lf 47615558 47615558) (.lf 47064832 54322630)))) (.spC (.spC (.spT (.lf 47645494 47645494) (.lf 47156846 54322563)) (.spT (.lf 47676788 47676788) (.lf 47225957 54345600))) (.spC (.spT (.lf 47709425 47709425) (.lf 47295147 54345634)) (.spT (.lf 47743391 47743391) (.lf 47387610 54368750))))) (.spC (.spC (.spC (.spT (.lf 47778673 47778673) (.lf 47456932 54368525)) (.spT (.lf 47815258 47815258) (.lf 47526517 54368525))) (.spC (.spT (.lf 47853132 47853132) (.lf 47619456 54391731)) (.spT (.lf 47892285 47892285) (.lf 47712553 54415005)))) (.spC (.spC (.spT (.lf 47932704 47932704) (.lf 47782298 54438291)) (.spT (.lf 47974378 47974378) (.lf 47875714 54461645))) (.spC (.spT (.lf 48017296 48017296) (.lf 47945867 54461645)) (.spT (.lf 48061448 48061448) (.lf 48039649 54485091))))))) = true) ∧
    (evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 66913961 79762319) (.lf 77863519 92536803)) (.spT (.lf 67143007 79756667) (.lf 78130044 92574878))) (.spC (.spT (.lf 67405799 79782947) (.lf 78435839 92651327)) (.spT (.lf 67669619 79809329) (.lf 78742829 92728074)))) (.spC (.spC (.spT (.lf 67932550 79835058) (.lf 79048786 92803999)) (.spT (.lf 68198431 79900320) (.lf 79358174 92920020))) (.spC (.spT (.lf 68499210 79920872) (.lf 79708172 92997993)) (.spT (.lf 68767309 79986678) (.lf 80020141 93114982))))) (.spC (.spC (.spC (.spT (.lf 69070589 80045336) (.lf 80373049 93231539)) (.spT (.lf 69408508 80138110) (.lf 80766264 93388825))) (.spC (.spT (.lf 69680634 80204933) (.lf 81082919 93507600)) (.spT (.lf 70021537 80577138) (.lf 81479607 93626606)))) (.spC (.spC (.spT (.lf 70294755 80684286) (.lf 81797533 93784673)) (.spT (.lf 70639337 80820553) (.lf 82198501 93985157))) (.spC (.spT (.lf 70984527 80957257) (.lf 82600177 94186191)) (.spT (.lf 71332150 81054275) (.lf 83004683 94347994)))))) = true) ∧
    (evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 120395052 143201988) (.lf 141706360 168664850)) (.spT (.lf 121297068 143508364) (.lf 143097002 169221107))) (.spC (.spT (.lf 122931180 144407147) (.lf 144359551 169782849)) (.spT (.lf 123809719 144817058) (.lf 146061235 170491884)))) (.spC (.spC (.spT (.lf 125586469 145279674) (.lf 147477688 171203486)) (.spT (.lf 126817708 145748449) (.lf 148923547 171926416))) (.spC (.spT (.lf 127729985 146316454) (.lf 150686065 172804239)) (.spT (.lf 129110171 146918370) (.lf 152314303 173692369))))) = true) ∧
    (evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 226982291 270401523) (.lf 269016048 321367454)) (.spT (.lf 231906956 273022415) (.lf 274852688 324020472))) (.spC (.spT (.lf 237408254 275622223) (.lf 281372746 327280501)) (.spT (.lf 243038490 278289634) (.lf 288045617 331173009)))) = true) ∧
    (evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 440972566 526568788) (.lf 440972566 526568788)) (.lf 604295739 726639675)) (.spT (.spC (.lf 461069483 536425341) (.lf 461069483 536425341)) (.lf 634371701 742890330))) = true) ∧
    (evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 764546784 926154461) (.lf 845459943 1025231798)) (.lf 865750981 1035377317)) (.spC (.lf 1174947760 1424366813) (.lf 1174947760 1424366813))) = true) ∧
    (evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1465750258 1801523817) (.lf 1741361418 2152301657)) (.spT (.lf 1991290628 2487505188) (.lf 2221687891 2800187187))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B6_sub_87, c4_B6_sub_88, c4_B6_sub_89, c4_B6_sub_90, c4_B6_sub_91, c4_B6_sub_92, c4_B6_sub_93, c4_B6_bot_s2_0⟩

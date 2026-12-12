-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:21:18.313813+00:00
-- url     : https://prove2.me/submissions/8a4f960a-b6b5-4406-a7d2-ab832f4301b6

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_57_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 319572484 350439731) (.lf 352631707 389697557)) (.spT (.lf 323018854 353819253) (.lf 356434598 393500448))) (.spC (.lf 483492130 553209064) (.lf 483492130 553209064))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_57_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 326194642 357308259) (.lf 359938915 397379583)) (.spT (.lf 330039765 360371651) (.lf 364181810 400915329))) (.spC (.lf 494480587 564607261) (.lf 494480587 564607261))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_57_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 333298693 363961957) (.lf 367777868 404905977)) (.spT (.lf 336569534 367169355) (.lf 371387072 408515181))) (.spC (.lf 506464867 575247030) (.lf 506464867 575247030))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_57_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 339951398 370310066) (.lf 375118784 412071337)) (.spT (.lf 342945099 373612744) (.lf 378422179 415741775))) (.spC (.lf 515705103 584858496) (.lf 515705103 584858496))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_57 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 319572484 350439731) (.lf 352631707 389697557)) (.spT (.lf 323018854 353819253) (.lf 356434598 393500448))) (.spC (.lf 483492130 553209064) (.lf 483492130 553209064))) (.spT (.spC (.spT (.lf 326194642 357308259) (.lf 359938915 397379583)) (.spT (.lf 330039765 360371651) (.lf 364181810 400915329))) (.spC (.lf 494480587 564607261) (.lf 494480587 564607261)))) (.spC (.spT (.spC (.spT (.lf 333298693 363961957) (.lf 367777868 404905977)) (.spT (.lf 336569534 367169355) (.lf 371387072 408515181))) (.spC (.lf 506464867 575247030) (.lf 506464867 575247030))) (.spT (.spC (.spT (.lf 339951398 370310066) (.lf 375118784 412071337)) (.spT (.lf 342945099 373612744) (.lf 378422179 415741775))) (.spC (.lf 515705103 584858496) (.lf 515705103 584858496))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B0b_sub_57_p0 c4_B0b_sub_57_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B0b_sub_57_p2 c4_B0b_sub_57_p3))

private theorem c4_B0b_sub_58_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 608213621 720074350) (.lf 608213621 720074350)) (.lf 731429312 893100639)) (.spT (.lf 623979551 735943901) (.lf 748775462 911731689))) (.spC (.spT (.lf 851603894 1076282929) (.lf 908377487 1168540017)) (.lf 920057910 1182017428))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_58_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 638822555 750687744) (.lf 766587066 930657109)) (.spT (.lf 651422606 764187411) (.lf 781707127 947706468))) (.spC (.spT (.lf 889698343 1119057838) (.lf 952982326 1215845105)) (.lf 962380574 1223363704))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_58 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 608213621 720074350) (.lf 608213621 720074350)) (.lf 731429312 893100639)) (.spT (.lf 623979551 735943901) (.lf 748775462 911731689))) (.spC (.spT (.lf 851603894 1076282929) (.lf 908377487 1168540017)) (.lf 920057910 1182017428))) (.spT (.spC (.spT (.lf 638822555 750687744) (.lf 766587066 930657109)) (.spT (.lf 651422606 764187411) (.lf 781707127 947706468))) (.spC (.spT (.lf 889698343 1119057838) (.lf 952982326 1215845105)) (.lf 962380574 1223363704)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B0b_sub_58_p0 c4_B0b_sub_58_p1)

private theorem c4_B0b_sub_59_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1150099960 1574522590) (.lf 1150099960 1574522590)) (.spC (.lf 1366358072 2011953771) (.lf 1366358072 2011953771))) (.spT (.spC (.lf 1202114531 1635715040) (.lf 1202114531 1635715040)) (.lf 1428153161 2077517817))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_59_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1578294120 2498550465) (.lf 1681761893 2762968106)) (.spT (.lf 1645885985 2569289338) (.lf 1755611717 2840174740))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_59 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1150099960 1574522590) (.lf 1150099960 1574522590)) (.spC (.lf 1366358072 2011953771) (.lf 1366358072 2011953771))) (.spT (.spC (.lf 1202114531 1635715040) (.lf 1202114531 1635715040)) (.lf 1428153161 2077517817))) (.spC (.spT (.lf 1578294120 2498550465) (.lf 1681761893 2762968106)) (.spT (.lf 1645885985 2569289338) (.lf 1755611717 2840174740)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0b_sub_59_p0 c4_B0b_sub_59_p1)

theorem c4_B0b_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0b_sub_61_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210161638994040039080628060160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 16401632 16401632) (.lf 21272323 21272323)) (.spT (.spT (.lf 15139120 15139120) (.lf 16249960 16495884)) (.lf 21231388 21231388))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210161638994040039080628060160, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 16168966 16415032) (.spT (.lf 15050451 15050451) (.lf 16153176 16383452))) (.lf 21170604 21170604)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 26143014 26143014) (.lf 28333736 28820896)) (.spT (.lf 26105202 26105202) (.lf 28306067 28779392))) (.spT (.lf 26049093 26049093) (.lf 28251050 28724375))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210200324620267707214218657792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15006613 15006613) (.lf 16111278 16341067)) (.spT (.lf 14963102 14963102) (.lf 16072020 16301809))) (.lf 21090695 21090695)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210200324620267707214218657792, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14919914 14919914) (.lf 16033067 16258413)) (.spT (.lf 14877044 14877044) (.lf 15986141 16211487))) (.lf 21012056 21012056)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25975397 25975397) (.lf 28181884 28670545)) (.spT (.lf 25902950 25902950) (.lf 28113415 28588382))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210239010246495375347809255424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14834491 14834491) (.lf 15942412 16169808)) (.spT (.lf 14792249 14792249) (.lf 15903566 16130962))) (.lf 20934660 20934660)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210239010246495375347809255424, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14750316 14750316) (.lf 15864890 16092477)) (.spT (.lf 14708688 14708688) (.lf 15826214 16046066))) (.lf 20858479 20858479)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25831724 25831724) (.lf 28048574 28519620)) (.spT (.lf 25761691 25761691) (.lf 27966400 28437446))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210277695872723043481399853056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14667362 14667362) (.lf 15775130 16002296)) (.spT (.lf 14626334 14626334) (.lf 15744379 15963858))) (.lf 20783486 20783486)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210277695872723043481399853056, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14585602 14585602) (.lf 15698253 15926810)) (.spT (.lf 14545162 14545162) (.lf 15667652 15888559))) (.lf 20709654 20709654)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_61_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25692826 25692826) (.lf 27898355 28376961)) (.spT (.lf 25625101 25625101) (.lf 27843920 28308917))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_61 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16401632 16401632) (.lf 21272323 21272323)) (.spT (.spT (.lf 15139120 15139120) (.lf 16249960 16495884)) (.lf 21231388 21231388))) (.spT (.spC (.lf 16168966 16415032) (.spT (.lf 15050451 15050451) (.lf 16153176 16383452))) (.lf 21170604 21170604))) (.spC (.spC (.spT (.lf 26143014 26143014) (.lf 28333736 28820896)) (.spT (.lf 26105202 26105202) (.lf 28306067 28779392))) (.spT (.lf 26049093 26049093) (.lf 28251050 28724375)))) (.spT (.spC (.spT (.spC (.spT (.lf 15006613 15006613) (.lf 16111278 16341067)) (.spT (.lf 14963102 14963102) (.lf 16072020 16301809))) (.lf 21090695 21090695)) (.spT (.spC (.spT (.lf 14919914 14919914) (.lf 16033067 16258413)) (.spT (.lf 14877044 14877044) (.lf 15986141 16211487))) (.lf 21012056 21012056))) (.spC (.spT (.lf 25975397 25975397) (.lf 28181884 28670545)) (.spT (.lf 25902950 25902950) (.lf 28113415 28588382))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14834491 14834491) (.lf 15942412 16169808)) (.spT (.lf 14792249 14792249) (.lf 15903566 16130962))) (.lf 20934660 20934660)) (.spT (.spC (.spT (.lf 14750316 14750316) (.lf 15864890 16092477)) (.spT (.lf 14708688 14708688) (.lf 15826214 16046066))) (.lf 20858479 20858479))) (.spC (.spT (.lf 25831724 25831724) (.lf 28048574 28519620)) (.spT (.lf 25761691 25761691) (.lf 27966400 28437446)))) (.spT (.spC (.spT (.spC (.spT (.lf 14667362 14667362) (.lf 15775130 16002296)) (.spT (.lf 14626334 14626334) (.lf 15744379 15963858))) (.lf 20783486 20783486)) (.spT (.spC (.spT (.lf 14585602 14585602) (.lf 15698253 15926810)) (.spT (.lf 14545162 14545162) (.lf 15667652 15888559))) (.lf 20709654 20709654))) (.spC (.spT (.lf 25692826 25692826) (.lf 27898355 28376961)) (.spT (.lf 25625101 25625101) (.lf 27843920 28308917)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210161638994040039080628060160, 0, true⟩) (by decide +kernel) c4_B0b_sub_61_p0 c4_B0b_sub_61_p1) c4_B0b_sub_61_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210200324620267707214218657792, 0, true⟩) (by decide +kernel) c4_B0b_sub_61_p3 c4_B0b_sub_61_p4) c4_B0b_sub_61_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210239010246495375347809255424, 0, true⟩) (by decide +kernel) c4_B0b_sub_61_p6 c4_B0b_sub_61_p7) c4_B0b_sub_61_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210277695872723043481399853056, 0, true⟩) (by decide +kernel) c4_B0b_sub_61_p9 c4_B0b_sub_61_p10) c4_B0b_sub_61_p11)))

private theorem c4_B0b_sub_62_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210316381498950711614990450688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14505011 14505011) (.lf 15624033 15839549)) (.spT (.lf 14465145 14465145) (.lf 15593607 15809123))) (.lf 20636959 20636959)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210316381498950711614990450688, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14425563 14425563) (.lf 15547967 15766438)) (.spT (.lf 14386260 14386260) (.lf 15510082 15728553))) (.lf 20565376 20565376)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25558493 25558493) (.lf 27784090 28251156)) (.spT (.lf 25492976 25492976) (.lf 27716225 28183290))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210355067125178379748581048320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14347234 14347234) (.lf 15471580 15690763)) (.spT (.lf 14308482 14308482) (.lf 15433863 15645502))) (.lf 20494882 20494882)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210355067125178379748581048320, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14270001 14270001) (.lf 15393829 15613185)) (.spT (.lf 14231787 14231787) (.lf 15356301 15575658))) (.lf 20425452 20425452)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25428528 25428528) (.lf 27662250 28128634)) (.spT (.lf 25365125 25365125) (.lf 27608275 28061165))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210393752751406047882171645952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14193840 14193840) (.lf 15330607 15543215)) (.spT (.lf 14156154 14156154) (.lf 15285824 15498432))) (.lf 20357064 20357064)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210393752751406047882171645952, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14118729 14118729) (.lf 15248556 15460123)) (.spT (.lf 14081560 14081560) (.lf 15218803 15422932))) (.lf 20289697 20289697)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25302744 25302744) (.lf 27548689 28001025)) (.spT (.lf 25241365 25241365) (.lf 27481399 27947193))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210432438377633716015762243584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14044646 14044646) (.lf 15180880 15388295)) (.spT (.lf 14007984 14007984) (.lf 15143835 15351251))) (.lf 20223330 20223330)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210432438377633716015762243584, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13971571 13971571) (.lf 15109496 15314657)) (.spT (.lf 13935405 13935405) (.lf 15065316 15277840))) (.lf 20157941 20157941)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_62_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25180966 25180966) (.lf 27427960 27882182)) (.spT (.lf 25121527 25121527) (.lf 27374390 27828612))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_62 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14505011 14505011) (.lf 15624033 15839549)) (.spT (.lf 14465145 14465145) (.lf 15593607 15809123))) (.lf 20636959 20636959)) (.spT (.spC (.spT (.lf 14425563 14425563) (.lf 15547967 15766438)) (.spT (.lf 14386260 14386260) (.lf 15510082 15728553))) (.lf 20565376 20565376))) (.spC (.spT (.lf 25558493 25558493) (.lf 27784090 28251156)) (.spT (.lf 25492976 25492976) (.lf 27716225 28183290)))) (.spT (.spC (.spT (.spC (.spT (.lf 14347234 14347234) (.lf 15471580 15690763)) (.spT (.lf 14308482 14308482) (.lf 15433863 15645502))) (.lf 20494882 20494882)) (.spT (.spC (.spT (.lf 14270001 14270001) (.lf 15393829 15613185)) (.spT (.lf 14231787 14231787) (.lf 15356301 15575658))) (.lf 20425452 20425452))) (.spC (.spT (.lf 25428528 25428528) (.lf 27662250 28128634)) (.spT (.lf 25365125 25365125) (.lf 27608275 28061165))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14193840 14193840) (.lf 15330607 15543215)) (.spT (.lf 14156154 14156154) (.lf 15285824 15498432))) (.lf 20357064 20357064)) (.spT (.spC (.spT (.lf 14118729 14118729) (.lf 15248556 15460123)) (.spT (.lf 14081560 14081560) (.lf 15218803 15422932))) (.lf 20289697 20289697))) (.spC (.spT (.lf 25302744 25302744) (.lf 27548689 28001025)) (.spT (.lf 25241365 25241365) (.lf 27481399 27947193)))) (.spT (.spC (.spT (.spC (.spT (.lf 14044646 14044646) (.lf 15180880 15388295)) (.spT (.lf 14007984 14007984) (.lf 15143835 15351251))) (.lf 20223330 20223330)) (.spT (.spC (.spT (.lf 13971571 13971571) (.lf 15109496 15314657)) (.spT (.lf 13935405 13935405) (.lf 15065316 15277840))) (.lf 20157941 20157941))) (.spC (.spT (.lf 25180966 25180966) (.lf 27427960 27882182)) (.spT (.lf 25121527 25121527) (.lf 27374390 27828612)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210316381498950711614990450688, 0, true⟩) (by decide +kernel) c4_B0b_sub_62_p0 c4_B0b_sub_62_p1) c4_B0b_sub_62_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210355067125178379748581048320, 0, true⟩) (by decide +kernel) c4_B0b_sub_62_p3 c4_B0b_sub_62_p4) c4_B0b_sub_62_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210393752751406047882171645952, 0, true⟩) (by decide +kernel) c4_B0b_sub_62_p6 c4_B0b_sub_62_p7) c4_B0b_sub_62_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210432438377633716015762243584, 0, true⟩) (by decide +kernel) c4_B0b_sub_62_p9 c4_B0b_sub_62_p10) c4_B0b_sub_62_p11)))

private theorem c4_B0b_sub_63_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210471124003861384149352841216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13899483 13899483) (.lf 15036452 15247305)) (.spT (.lf 13863802 13863802) (.lf 14999760 15203274))) (.lf 20093510 20093510)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210471124003861384149352841216, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13828361 13828361) (.lf 14965727 15175537)) (.spT (.lf 13793157 13793157) (.lf 14936554 15139070))) (.lf 20030018 20030018)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25063028 25063028) (.lf 27323685 27777475)) (.spT (.lf 25005449 25005449) (.lf 27270423 27710897))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210509809630089052282943438848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13758187 13758187) (.lf 14894086 15100952)) (.spT (.lf 13723449 13723449) (.lf 14865081 15071947))) (.lf 19967446 19967446)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210509809630089052282943438848, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13688941 13688941) (.lf 14836076 15043055)) (.spT (.lf 13654661 13654661) (.lf 14799961 14999717))) (.lf 19905776 19905776)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24948772 24948772) (.lf 27224505 27664531)) (.spT (.lf 24892978 24892978) (.lf 27171332 27611358))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210548495256316720416534036480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13620605 13620605) (.lf 14763844 14965555)) (.spT (.lf 13586773 13586773) (.lf 14735065 14936776))) (.lf 19844988 19844988)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210548495256316720416534036480, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13553161 13553161) (.lf 14706229 14906824)) (.spT (.lf 13519769 13519769) (.lf 14670395 14870990))) (.lf 19785067 19785067)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24838050 24838050) (.lf 27118312 27557752)) (.spT (.lf 24783970 24783970) (.lf 27065450 27504890))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210587180882544388550124634112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13486592 13486592) (.lf 14632343 14838316)) (.spT (.lf 13453630 13453630) (.lf 14603764 14802593))) (.lf 19725994 19725994)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210587180882544388550124634112, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13420881 13420881) (.lf 14568284 14767243)) (.spT (.lf 13388341 13388341) (.lf 14539802 14738761))) (.lf 19667753 19667753)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_63_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24730721 24730721) (.lf 27019731 27451836)) (.spT (.lf 24678287 24678287) (.lf 26966958 27399064))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_63 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13899483 13899483) (.lf 15036452 15247305)) (.spT (.lf 13863802 13863802) (.lf 14999760 15203274))) (.lf 20093510 20093510)) (.spT (.spC (.spT (.lf 13828361 13828361) (.lf 14965727 15175537)) (.spT (.lf 13793157 13793157) (.lf 14936554 15139070))) (.lf 20030018 20030018))) (.spC (.spT (.lf 25063028 25063028) (.lf 27323685 27777475)) (.spT (.lf 25005449 25005449) (.lf 27270423 27710897)))) (.spT (.spC (.spT (.spC (.spT (.lf 13758187 13758187) (.lf 14894086 15100952)) (.spT (.lf 13723449 13723449) (.lf 14865081 15071947))) (.lf 19967446 19967446)) (.spT (.spC (.spT (.lf 13688941 13688941) (.lf 14836076 15043055)) (.spT (.lf 13654661 13654661) (.lf 14799961 14999717))) (.lf 19905776 19905776))) (.spC (.spT (.lf 24948772 24948772) (.lf 27224505 27664531)) (.spT (.lf 24892978 24892978) (.lf 27171332 27611358))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13620605 13620605) (.lf 14763844 14965555)) (.spT (.lf 13586773 13586773) (.lf 14735065 14936776))) (.lf 19844988 19844988)) (.spT (.spC (.spT (.lf 13553161 13553161) (.lf 14706229 14906824)) (.spT (.lf 13519769 13519769) (.lf 14670395 14870990))) (.lf 19785067 19785067))) (.spC (.spT (.lf 24838050 24838050) (.lf 27118312 27557752)) (.spT (.lf 24783970 24783970) (.lf 27065450 27504890)))) (.spT (.spC (.spT (.spC (.spT (.lf 13486592 13486592) (.lf 14632343 14838316)) (.spT (.lf 13453630 13453630) (.lf 14603764 14802593))) (.lf 19725994 19725994)) (.spT (.spC (.spT (.lf 13420881 13420881) (.lf 14568284 14767243)) (.spT (.lf 13388341 13388341) (.lf 14539802 14738761))) (.lf 19667753 19667753))) (.spC (.spT (.lf 24730721 24730721) (.lf 27019731 27451836)) (.spT (.lf 24678287 24678287) (.lf 26966958 27399064)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210471124003861384149352841216, 0, true⟩) (by decide +kernel) c4_B0b_sub_63_p0 c4_B0b_sub_63_p1) c4_B0b_sub_63_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210509809630089052282943438848, 0, true⟩) (by decide +kernel) c4_B0b_sub_63_p3 c4_B0b_sub_63_p4) c4_B0b_sub_63_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210548495256316720416534036480, 0, true⟩) (by decide +kernel) c4_B0b_sub_63_p6 c4_B0b_sub_63_p7) c4_B0b_sub_63_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210587180882544388550124634112, 0, true⟩) (by decide +kernel) c4_B0b_sub_63_p9 c4_B0b_sub_63_p10) c4_B0b_sub_63_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 319572484 350439731) (.lf 352631707 389697557)) (.spT (.lf 323018854 353819253) (.lf 356434598 393500448))) (.spC (.lf 483492130 553209064) (.lf 483492130 553209064))) (.spT (.spC (.spT (.lf 326194642 357308259) (.lf 359938915 397379583)) (.spT (.lf 330039765 360371651) (.lf 364181810 400915329))) (.spC (.lf 494480587 564607261) (.lf 494480587 564607261)))) (.spC (.spT (.spC (.spT (.lf 333298693 363961957) (.lf 367777868 404905977)) (.spT (.lf 336569534 367169355) (.lf 371387072 408515181))) (.spC (.lf 506464867 575247030) (.lf 506464867 575247030))) (.spT (.spC (.spT (.lf 339951398 370310066) (.lf 375118784 412071337)) (.spT (.lf 342945099 373612744) (.lf 378422179 415741775))) (.spC (.lf 515705103 584858496) (.lf 515705103 584858496))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 608213621 720074350) (.lf 608213621 720074350)) (.lf 731429312 893100639)) (.spT (.lf 623979551 735943901) (.lf 748775462 911731689))) (.spC (.spT (.lf 851603894 1076282929) (.lf 908377487 1168540017)) (.lf 920057910 1182017428))) (.spT (.spC (.spT (.lf 638822555 750687744) (.lf 766587066 930657109)) (.spT (.lf 651422606 764187411) (.lf 781707127 947706468))) (.spC (.spT (.lf 889698343 1119057838) (.lf 952982326 1215845105)) (.lf 962380574 1223363704)))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1150099960 1574522590) (.lf 1150099960 1574522590)) (.spC (.lf 1366358072 2011953771) (.lf 1366358072 2011953771))) (.spT (.spC (.lf 1202114531 1635715040) (.lf 1202114531 1635715040)) (.lf 1428153161 2077517817))) (.spC (.spT (.lf 1578294120 2498550465) (.lf 1681761893 2762968106)) (.spT (.lf 1645885985 2569289338) (.lf 1755611717 2840174740)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16401632 16401632) (.lf 21272323 21272323)) (.spT (.spT (.lf 15139120 15139120) (.lf 16249960 16495884)) (.lf 21231388 21231388))) (.spT (.spC (.lf 16168966 16415032) (.spT (.lf 15050451 15050451) (.lf 16153176 16383452))) (.lf 21170604 21170604))) (.spC (.spC (.spT (.lf 26143014 26143014) (.lf 28333736 28820896)) (.spT (.lf 26105202 26105202) (.lf 28306067 28779392))) (.spT (.lf 26049093 26049093) (.lf 28251050 28724375)))) (.spT (.spC (.spT (.spC (.spT (.lf 15006613 15006613) (.lf 16111278 16341067)) (.spT (.lf 14963102 14963102) (.lf 16072020 16301809))) (.lf 21090695 21090695)) (.spT (.spC (.spT (.lf 14919914 14919914) (.lf 16033067 16258413)) (.spT (.lf 14877044 14877044) (.lf 15986141 16211487))) (.lf 21012056 21012056))) (.spC (.spT (.lf 25975397 25975397) (.lf 28181884 28670545)) (.spT (.lf 25902950 25902950) (.lf 28113415 28588382))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14834491 14834491) (.lf 15942412 16169808)) (.spT (.lf 14792249 14792249) (.lf 15903566 16130962))) (.lf 20934660 20934660)) (.spT (.spC (.spT (.lf 14750316 14750316) (.lf 15864890 16092477)) (.spT (.lf 14708688 14708688) (.lf 15826214 16046066))) (.lf 20858479 20858479))) (.spC (.spT (.lf 25831724 25831724) (.lf 28048574 28519620)) (.spT (.lf 25761691 25761691) (.lf 27966400 28437446)))) (.spT (.spC (.spT (.spC (.spT (.lf 14667362 14667362) (.lf 15775130 16002296)) (.spT (.lf 14626334 14626334) (.lf 15744379 15963858))) (.lf 20783486 20783486)) (.spT (.spC (.spT (.lf 14585602 14585602) (.lf 15698253 15926810)) (.spT (.lf 14545162 14545162) (.lf 15667652 15888559))) (.lf 20709654 20709654))) (.spC (.spT (.lf 25692826 25692826) (.lf 27898355 28376961)) (.spT (.lf 25625101 25625101) (.lf 27843920 28308917)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14505011 14505011) (.lf 15624033 15839549)) (.spT (.lf 14465145 14465145) (.lf 15593607 15809123))) (.lf 20636959 20636959)) (.spT (.spC (.spT (.lf 14425563 14425563) (.lf 15547967 15766438)) (.spT (.lf 14386260 14386260) (.lf 15510082 15728553))) (.lf 20565376 20565376))) (.spC (.spT (.lf 25558493 25558493) (.lf 27784090 28251156)) (.spT (.lf 25492976 25492976) (.lf 27716225 28183290)))) (.spT (.spC (.spT (.spC (.spT (.lf 14347234 14347234) (.lf 15471580 15690763)) (.spT (.lf 14308482 14308482) (.lf 15433863 15645502))) (.lf 20494882 20494882)) (.spT (.spC (.spT (.lf 14270001 14270001) (.lf 15393829 15613185)) (.spT (.lf 14231787 14231787) (.lf 15356301 15575658))) (.lf 20425452 20425452))) (.spC (.spT (.lf 25428528 25428528) (.lf 27662250 28128634)) (.spT (.lf 25365125 25365125) (.lf 27608275 28061165))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14193840 14193840) (.lf 15330607 15543215)) (.spT (.lf 14156154 14156154) (.lf 15285824 15498432))) (.lf 20357064 20357064)) (.spT (.spC (.spT (.lf 14118729 14118729) (.lf 15248556 15460123)) (.spT (.lf 14081560 14081560) (.lf 15218803 15422932))) (.lf 20289697 20289697))) (.spC (.spT (.lf 25302744 25302744) (.lf 27548689 28001025)) (.spT (.lf 25241365 25241365) (.lf 27481399 27947193)))) (.spT (.spC (.spT (.spC (.spT (.lf 14044646 14044646) (.lf 15180880 15388295)) (.spT (.lf 14007984 14007984) (.lf 15143835 15351251))) (.lf 20223330 20223330)) (.spT (.spC (.spT (.lf 13971571 13971571) (.lf 15109496 15314657)) (.spT (.lf 13935405 13935405) (.lf 15065316 15277840))) (.lf 20157941 20157941))) (.spC (.spT (.lf 25180966 25180966) (.lf 27427960 27882182)) (.spT (.lf 25121527 25121527) (.lf 27374390 27828612)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13899483 13899483) (.lf 15036452 15247305)) (.spT (.lf 13863802 13863802) (.lf 14999760 15203274))) (.lf 20093510 20093510)) (.spT (.spC (.spT (.lf 13828361 13828361) (.lf 14965727 15175537)) (.spT (.lf 13793157 13793157) (.lf 14936554 15139070))) (.lf 20030018 20030018))) (.spC (.spT (.lf 25063028 25063028) (.lf 27323685 27777475)) (.spT (.lf 25005449 25005449) (.lf 27270423 27710897)))) (.spT (.spC (.spT (.spC (.spT (.lf 13758187 13758187) (.lf 14894086 15100952)) (.spT (.lf 13723449 13723449) (.lf 14865081 15071947))) (.lf 19967446 19967446)) (.spT (.spC (.spT (.lf 13688941 13688941) (.lf 14836076 15043055)) (.spT (.lf 13654661 13654661) (.lf 14799961 14999717))) (.lf 19905776 19905776))) (.spC (.spT (.lf 24948772 24948772) (.lf 27224505 27664531)) (.spT (.lf 24892978 24892978) (.lf 27171332 27611358))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13620605 13620605) (.lf 14763844 14965555)) (.spT (.lf 13586773 13586773) (.lf 14735065 14936776))) (.lf 19844988 19844988)) (.spT (.spC (.spT (.lf 13553161 13553161) (.lf 14706229 14906824)) (.spT (.lf 13519769 13519769) (.lf 14670395 14870990))) (.lf 19785067 19785067))) (.spC (.spT (.lf 24838050 24838050) (.lf 27118312 27557752)) (.spT (.lf 24783970 24783970) (.lf 27065450 27504890)))) (.spT (.spC (.spT (.spC (.spT (.lf 13486592 13486592) (.lf 14632343 14838316)) (.spT (.lf 13453630 13453630) (.lf 14603764 14802593))) (.lf 19725994 19725994)) (.spT (.spC (.spT (.lf 13420881 13420881) (.lf 14568284 14767243)) (.spT (.lf 13388341 13388341) (.lf 14539802 14738761))) (.lf 19667753 19667753))) (.spC (.spT (.lf 24730721 24730721) (.lf 27019731 27451836)) (.spT (.lf 24678287 24678287) (.lf 26966958 27399064)))))) = true) :=
  ⟨c4_B0b_sub_57, c4_B0b_sub_58, c4_B0b_sub_59, c4_B0b_bot_s0_4, c4_B0b_sub_61, c4_B0b_sub_62, c4_B0b_sub_63⟩

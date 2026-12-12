-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:37:44.807737+00:00
-- url     : https://prove2.me/submissions/b6250a8c-f7e6-48b1-8632-61f037d2fba4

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_77_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 350135167 393810942) (.lf 386356047 437577838)) (.spT (.lf 355993728 399543241) (.lf 392820666 444042457))) (.spC (.lf 531817014 620896966) (.lf 531817014 620896966))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_77_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 361609309 404756058) (.lf 399017168 449957221)) (.spT (.lf 367303944 410327963) (.lf 405300903 456240956))) (.spC (.lf 549244979 638745637) (.lf 549244979 638745637))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_77_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 372384275 415558540) (.lf 410906786 462106574)) (.spT (.lf 377887491 420740735) (.lf 416979300 467976671))) (.spC (.lf 566168226 656307074) (.lf 566168226 656307074))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_77_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 383084851 425931590) (.lf 422714319 473817196)) (.spT (.lf 387526589 430680495) (.lf 428539122 479225942))) (.spC (.lf 583836399 672831319) (.lf 583836399 672831319))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_77 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 350135167 393810942) (.lf 386356047 437577838)) (.spT (.lf 355993728 399543241) (.lf 392820666 444042457))) (.spC (.lf 531817014 620896966) (.lf 531817014 620896966))) (.spT (.spC (.spT (.lf 361609309 404756058) (.lf 399017168 449957221)) (.spT (.lf 367303944 410327963) (.lf 405300903 456240956))) (.spC (.lf 549244979 638745637) (.lf 549244979 638745637)))) (.spC (.spT (.spC (.spT (.lf 372384275 415558540) (.lf 410906786 462106574)) (.spT (.lf 377887491 420740735) (.lf 416979300 467976671))) (.spC (.lf 566168226 656307074) (.lf 566168226 656307074))) (.spT (.spC (.spT (.lf 383084851 425931590) (.lf 422714319 473817196)) (.spT (.lf 387526589 430680495) (.lf 428539122 479225942))) (.spC (.lf 583836399 672831319) (.lf 583836399 672831319))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B0d_sub_77_p0 c4_B0d_sub_77_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B0d_sub_77_p2 c4_B0d_sub_77_p3))

private theorem c4_B0d_sub_78_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 671747642 808894627) (.lf 671747642 808894627)) (.lf 804367348 1002058112)) (.spT (.lf 692112133 831973239) (.lf 832324505 1028867208))) (.spC (.spT (.lf 936521124 1202560644) (.lf 998955866 1304017099)) (.lf 1016829828 1323877056))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_78_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 716550249 853826965) (.lf 787282677 955312622)) (.spT (.lf 736271634 875800742) (.lf 810690487 978720432))) (.spC (.spT (.lf 998984924 1268964242) (.lf 1065583919 1373025172)) (.lf 1082497950 1388882075))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_78 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 671747642 808894627) (.lf 671747642 808894627)) (.lf 804367348 1002058112)) (.spT (.lf 692112133 831973239) (.lf 832324505 1028867208))) (.spC (.spT (.lf 936521124 1202560644) (.lf 998955866 1304017099)) (.lf 1016829828 1323877056))) (.spT (.spC (.spT (.lf 716550249 853826965) (.lf 787282677 955312622)) (.spT (.lf 736271634 875800742) (.lf 810690487 978720432))) (.spC (.spT (.lf 998984924 1268964242) (.lf 1065583919 1373025172)) (.lf 1082497950 1388882075)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B0d_sub_78_p0 c4_B0d_sub_78_p1)

private theorem c4_B0d_sub_79_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1265206102 1751932686) (.lf 1265206102 1751932686)) (.spC (.lf 1503108104 2216922963) (.lf 1503108104 2216922963))) (.spT (.spC (.lf 1344361276 1838606184) (.lf 1344361276 1838606184)) (.lf 1597147157 2309707144))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_79_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1725216246 2717203007) (.lf 1944006663 3273145872)) (.spT (.lf 1826200324 2815119964) (.lf 2053528166 3372073175))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_79 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1265206102 1751932686) (.lf 1265206102 1751932686)) (.spC (.lf 1503108104 2216922963) (.lf 1503108104 2216922963))) (.spT (.spC (.lf 1344361276 1838606184) (.lf 1344361276 1838606184)) (.lf 1597147157 2309707144))) (.spC (.spT (.lf 1725216246 2717203007) (.lf 1944006663 3273145872)) (.spT (.lf 1826200324 2815119964) (.lf 2053528166 3372073175)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0d_sub_79_p0 c4_B0d_sub_79_p1)

theorem c4_B0d_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0d_sub_81_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15525437 15525437) (.lf 16593721 17240269)) (.spT (.lf 15503019 15503019) (.lf 16569508 17216056))) (.lf 22505454 22505454)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15480686 15480686) (.lf 16537264 17192145)) (.spT (.lf 15458437 15458437) (.lf 16521161 17167991))) (.lf 22453094 22453094)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28098443 28098443) (.lf 30263929 31497941)) (.spT (.lf 28039928 28039928) (.lf 30204992 31439005))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 15436270 15436270) (.lf 16499678 17147955)) (.spT (.lf 15414186 15414186) (.lf 16475520 17123798))) (.spT (.lf 15381213 15381213) (.lf 16443357 17091635))) (.lf 22375317 22375317)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.lf 27953031 27953031) (.lf 30057881 31337632)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15337534 15337534) (.lf 16400412 17044068)) (.spT (.lf 15294178 15294178) (.lf 16360528 17004184))) (.lf 22273013 22273013)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15251139 15251139) (.lf 16312698 16956769)) (.spT (.lf 15208415 15208415) (.lf 16265023 16909094))) (.lf 22172275 22172275)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27838771 27838771) (.lf 29992588 31214481)) (.spT (.lf 27726305 27726305) (.lf 29890224 31097493))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15166003 15166003) (.lf 16225300 16863815)) (.spT (.lf 15123898 15123898) (.lf 16185784 16824299))) (.lf 22073069 22073069)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15082098 15082098) (.lf 16138280 16777403)) (.spT (.lf 15040599 15040599) (.lf 16098976 16738099))) (.lf 21975362 21975362)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27615595 27615595) (.lf 29773682 30979173)) (.spT (.lf 27506602 27506602) (.lf 29657605 30863096))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14999399 14999399) (.lf 16044187 16675401)) (.spT (.lf 14958493 14958493) (.lf 16012881 16644095))) (.lf 21879120 21879120)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p12 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14917878 14917878) (.lf 15965922 16596371)) (.spT (.lf 14877552 14877552) (.lf 15934769 16573006))) (.lf 21784312 21784312)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_81_p13 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27399289 27399289) (.lf 29527555 30747894)) (.spT (.lf 27293618 27293618) (.lf 29441301 30647264))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_81 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15525437 15525437) (.lf 16593721 17240269)) (.spT (.lf 15503019 15503019) (.lf 16569508 17216056))) (.lf 22505454 22505454)) (.spT (.spC (.spT (.lf 15480686 15480686) (.lf 16537264 17192145)) (.spT (.lf 15458437 15458437) (.lf 16521161 17167991))) (.lf 22453094 22453094))) (.spC (.spT (.lf 28098443 28098443) (.lf 30263929 31497941)) (.spT (.lf 28039928 28039928) (.lf 30204992 31439005)))) (.spT (.spT (.spC (.spC (.spT (.lf 15436270 15436270) (.lf 16499678 17147955)) (.spT (.lf 15414186 15414186) (.lf 16475520 17123798))) (.spT (.lf 15381213 15381213) (.lf 16443357 17091635))) (.lf 22375317 22375317)) (.spT (.lf 27953031 27953031) (.lf 30057881 31337632)))) (.spT (.spC (.spT (.spC (.spT (.lf 15337534 15337534) (.lf 16400412 17044068)) (.spT (.lf 15294178 15294178) (.lf 16360528 17004184))) (.lf 22273013 22273013)) (.spT (.spC (.spT (.lf 15251139 15251139) (.lf 16312698 16956769)) (.spT (.lf 15208415 15208415) (.lf 16265023 16909094))) (.lf 22172275 22172275))) (.spC (.spT (.lf 27838771 27838771) (.lf 29992588 31214481)) (.spT (.lf 27726305 27726305) (.lf 29890224 31097493))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15166003 15166003) (.lf 16225300 16863815)) (.spT (.lf 15123898 15123898) (.lf 16185784 16824299))) (.lf 22073069 22073069)) (.spT (.spC (.spT (.lf 15082098 15082098) (.lf 16138280 16777403)) (.spT (.lf 15040599 15040599) (.lf 16098976 16738099))) (.lf 21975362 21975362))) (.spC (.spT (.lf 27615595 27615595) (.lf 29773682 30979173)) (.spT (.lf 27506602 27506602) (.lf 29657605 30863096)))) (.spT (.spC (.spT (.spC (.spT (.lf 14999399 14999399) (.lf 16044187 16675401)) (.spT (.lf 14958493 14958493) (.lf 16012881 16644095))) (.lf 21879120 21879120)) (.spT (.spC (.spT (.lf 14917878 14917878) (.lf 15965922 16596371)) (.spT (.lf 14877552 14877552) (.lf 15934769 16573006))) (.lf 21784312 21784312))) (.spC (.spT (.lf 27399289 27399289) (.lf 29527555 30747894)) (.spT (.lf 27293618 27293618) (.lf 29441301 30647264)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩) (by decide +kernel) c4_B0d_sub_81_p0 c4_B0d_sub_81_p1) c4_B0d_sub_81_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_81_p3 c4_B0d_sub_81_p4)) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩) (by decide +kernel) c4_B0d_sub_81_p5 c4_B0d_sub_81_p6) c4_B0d_sub_81_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩) (by decide +kernel) c4_B0d_sub_81_p8 c4_B0d_sub_81_p9) c4_B0d_sub_81_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩) (by decide +kernel) c4_B0d_sub_81_p11 c4_B0d_sub_81_p12) c4_B0d_sub_81_p13)))

private theorem c4_B0d_sub_82_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14837512 14837512) (.lf 15893476 16526538)) (.spT (.lf 14797754 14797754) (.lf 15846959 16480020))) (.lf 21690908 21690908)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14758275 14758275) (.lf 15810880 16439230)) (.spT (.lf 14719073 14719073) (.lf 15772373 16400723))) (.lf 21598877 21598877)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27189556 27189556) (.lf 29312125 30530899)) (.spT (.lf 27087067 27087067) (.lf 29212230 30416733))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14680144 14680144) (.lf 15726168 16356925)) (.spT (.lf 14641486 14641486) (.lf 15687849 16318606))) (.lf 21508191 21508191)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14603095 14603095) (.lf 15649631 16279571)) (.spT (.lf 14564970 14564970) (.lf 15611480 16241420))) (.lf 21418822 21418822)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26986119 26986119) (.lf 29105959 30322564)) (.spT (.lf 26886680 26886680) (.lf 28992375 30180583))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14527107 14527107) (.lf 15573424 16197937)) (.spT (.lf 14489504 14489504) (.lf 15535440 16159953))) (.lf 21330742 21330742)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14452157 14452157) (.lf 15497530 16121277)) (.spT (.lf 14415065 14415065) (.lf 15459731 16083478))) (.lf 21243925 21243925)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26788717 26788717) (.lf 28907676 30108163)) (.spT (.lf 26692201 26692201) (.lf 28794976 29981375))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14378224 14378224) (.lf 15424428 16045589)) (.spT (.lf 14341633 14341633) (.lf 15386880 16008042))) (.lf 21158344 21158344)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14305288 14305288) (.lf 15341725 15964699)) (.spT (.lf 14269187 14269187) (.lf 15311819 15934793))) (.lf 21073975 21073975)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_82_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26597102 26597102) (.lf 28710779 29911993)) (.spT (.lf 26503390 26503390) (.lf 28598955 29800169))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_82 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14837512 14837512) (.lf 15893476 16526538)) (.spT (.lf 14797754 14797754) (.lf 15846959 16480020))) (.lf 21690908 21690908)) (.spT (.spC (.spT (.lf 14758275 14758275) (.lf 15810880 16439230)) (.spT (.lf 14719073 14719073) (.lf 15772373 16400723))) (.lf 21598877 21598877))) (.spC (.spT (.lf 27189556 27189556) (.lf 29312125 30530899)) (.spT (.lf 27087067 27087067) (.lf 29212230 30416733)))) (.spT (.spC (.spT (.spC (.spT (.lf 14680144 14680144) (.lf 15726168 16356925)) (.spT (.lf 14641486 14641486) (.lf 15687849 16318606))) (.lf 21508191 21508191)) (.spT (.spC (.spT (.lf 14603095 14603095) (.lf 15649631 16279571)) (.spT (.lf 14564970 14564970) (.lf 15611480 16241420))) (.lf 21418822 21418822))) (.spC (.spT (.lf 26986119 26986119) (.lf 29105959 30322564)) (.spT (.lf 26886680 26886680) (.lf 28992375 30180583))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14527107 14527107) (.lf 15573424 16197937)) (.spT (.lf 14489504 14489504) (.lf 15535440 16159953))) (.lf 21330742 21330742)) (.spT (.spC (.spT (.lf 14452157 14452157) (.lf 15497530 16121277)) (.spT (.lf 14415065 14415065) (.lf 15459731 16083478))) (.lf 21243925 21243925))) (.spC (.spT (.lf 26788717 26788717) (.lf 28907676 30108163)) (.spT (.lf 26692201 26692201) (.lf 28794976 29981375)))) (.spT (.spC (.spT (.spC (.spT (.lf 14378224 14378224) (.lf 15424428 16045589)) (.spT (.lf 14341633 14341633) (.lf 15386880 16008042))) (.lf 21158344 21158344)) (.spT (.spC (.spT (.lf 14305288 14305288) (.lf 15341725 15964699)) (.spT (.lf 14269187 14269187) (.lf 15311819 15934793))) (.lf 21073975 21073975))) (.spC (.spT (.lf 26597102 26597102) (.lf 28710779 29911993)) (.spT (.lf 26503390 26503390) (.lf 28598955 29800169)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩) (by decide +kernel) c4_B0d_sub_82_p0 c4_B0d_sub_82_p1) c4_B0d_sub_82_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩) (by decide +kernel) c4_B0d_sub_82_p3 c4_B0d_sub_82_p4) c4_B0d_sub_82_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩) (by decide +kernel) c4_B0d_sub_82_p6 c4_B0d_sub_82_p7) c4_B0d_sub_82_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩) (by decide +kernel) c4_B0d_sub_82_p9 c4_B0d_sub_82_p10) c4_B0d_sub_82_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 350135167 393810942) (.lf 386356047 437577838)) (.spT (.lf 355993728 399543241) (.lf 392820666 444042457))) (.spC (.lf 531817014 620896966) (.lf 531817014 620896966))) (.spT (.spC (.spT (.lf 361609309 404756058) (.lf 399017168 449957221)) (.spT (.lf 367303944 410327963) (.lf 405300903 456240956))) (.spC (.lf 549244979 638745637) (.lf 549244979 638745637)))) (.spC (.spT (.spC (.spT (.lf 372384275 415558540) (.lf 410906786 462106574)) (.spT (.lf 377887491 420740735) (.lf 416979300 467976671))) (.spC (.lf 566168226 656307074) (.lf 566168226 656307074))) (.spT (.spC (.spT (.lf 383084851 425931590) (.lf 422714319 473817196)) (.spT (.lf 387526589 430680495) (.lf 428539122 479225942))) (.spC (.lf 583836399 672831319) (.lf 583836399 672831319))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 671747642 808894627) (.lf 671747642 808894627)) (.lf 804367348 1002058112)) (.spT (.lf 692112133 831973239) (.lf 832324505 1028867208))) (.spC (.spT (.lf 936521124 1202560644) (.lf 998955866 1304017099)) (.lf 1016829828 1323877056))) (.spT (.spC (.spT (.lf 716550249 853826965) (.lf 787282677 955312622)) (.spT (.lf 736271634 875800742) (.lf 810690487 978720432))) (.spC (.spT (.lf 998984924 1268964242) (.lf 1065583919 1373025172)) (.lf 1082497950 1388882075)))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1265206102 1751932686) (.lf 1265206102 1751932686)) (.spC (.lf 1503108104 2216922963) (.lf 1503108104 2216922963))) (.spT (.spC (.lf 1344361276 1838606184) (.lf 1344361276 1838606184)) (.lf 1597147157 2309707144))) (.spC (.spT (.lf 1725216246 2717203007) (.lf 1944006663 3273145872)) (.spT (.lf 1826200324 2815119964) (.lf 2053528166 3372073175)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15525437 15525437) (.lf 16593721 17240269)) (.spT (.lf 15503019 15503019) (.lf 16569508 17216056))) (.lf 22505454 22505454)) (.spT (.spC (.spT (.lf 15480686 15480686) (.lf 16537264 17192145)) (.spT (.lf 15458437 15458437) (.lf 16521161 17167991))) (.lf 22453094 22453094))) (.spC (.spT (.lf 28098443 28098443) (.lf 30263929 31497941)) (.spT (.lf 28039928 28039928) (.lf 30204992 31439005)))) (.spT (.spT (.spC (.spC (.spT (.lf 15436270 15436270) (.lf 16499678 17147955)) (.spT (.lf 15414186 15414186) (.lf 16475520 17123798))) (.spT (.lf 15381213 15381213) (.lf 16443357 17091635))) (.lf 22375317 22375317)) (.spT (.lf 27953031 27953031) (.lf 30057881 31337632)))) (.spT (.spC (.spT (.spC (.spT (.lf 15337534 15337534) (.lf 16400412 17044068)) (.spT (.lf 15294178 15294178) (.lf 16360528 17004184))) (.lf 22273013 22273013)) (.spT (.spC (.spT (.lf 15251139 15251139) (.lf 16312698 16956769)) (.spT (.lf 15208415 15208415) (.lf 16265023 16909094))) (.lf 22172275 22172275))) (.spC (.spT (.lf 27838771 27838771) (.lf 29992588 31214481)) (.spT (.lf 27726305 27726305) (.lf 29890224 31097493))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15166003 15166003) (.lf 16225300 16863815)) (.spT (.lf 15123898 15123898) (.lf 16185784 16824299))) (.lf 22073069 22073069)) (.spT (.spC (.spT (.lf 15082098 15082098) (.lf 16138280 16777403)) (.spT (.lf 15040599 15040599) (.lf 16098976 16738099))) (.lf 21975362 21975362))) (.spC (.spT (.lf 27615595 27615595) (.lf 29773682 30979173)) (.spT (.lf 27506602 27506602) (.lf 29657605 30863096)))) (.spT (.spC (.spT (.spC (.spT (.lf 14999399 14999399) (.lf 16044187 16675401)) (.spT (.lf 14958493 14958493) (.lf 16012881 16644095))) (.lf 21879120 21879120)) (.spT (.spC (.spT (.lf 14917878 14917878) (.lf 15965922 16596371)) (.spT (.lf 14877552 14877552) (.lf 15934769 16573006))) (.lf 21784312 21784312))) (.spC (.spT (.lf 27399289 27399289) (.lf 29527555 30747894)) (.spT (.lf 27293618 27293618) (.lf 29441301 30647264)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14837512 14837512) (.lf 15893476 16526538)) (.spT (.lf 14797754 14797754) (.lf 15846959 16480020))) (.lf 21690908 21690908)) (.spT (.spC (.spT (.lf 14758275 14758275) (.lf 15810880 16439230)) (.spT (.lf 14719073 14719073) (.lf 15772373 16400723))) (.lf 21598877 21598877))) (.spC (.spT (.lf 27189556 27189556) (.lf 29312125 30530899)) (.spT (.lf 27087067 27087067) (.lf 29212230 30416733)))) (.spT (.spC (.spT (.spC (.spT (.lf 14680144 14680144) (.lf 15726168 16356925)) (.spT (.lf 14641486 14641486) (.lf 15687849 16318606))) (.lf 21508191 21508191)) (.spT (.spC (.spT (.lf 14603095 14603095) (.lf 15649631 16279571)) (.spT (.lf 14564970 14564970) (.lf 15611480 16241420))) (.lf 21418822 21418822))) (.spC (.spT (.lf 26986119 26986119) (.lf 29105959 30322564)) (.spT (.lf 26886680 26886680) (.lf 28992375 30180583))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14527107 14527107) (.lf 15573424 16197937)) (.spT (.lf 14489504 14489504) (.lf 15535440 16159953))) (.lf 21330742 21330742)) (.spT (.spC (.spT (.lf 14452157 14452157) (.lf 15497530 16121277)) (.spT (.lf 14415065 14415065) (.lf 15459731 16083478))) (.lf 21243925 21243925))) (.spC (.spT (.lf 26788717 26788717) (.lf 28907676 30108163)) (.spT (.lf 26692201 26692201) (.lf 28794976 29981375)))) (.spT (.spC (.spT (.spC (.spT (.lf 14378224 14378224) (.lf 15424428 16045589)) (.spT (.lf 14341633 14341633) (.lf 15386880 16008042))) (.lf 21158344 21158344)) (.spT (.spC (.spT (.lf 14305288 14305288) (.lf 15341725 15964699)) (.spT (.lf 14269187 14269187) (.lf 15311819 15934793))) (.lf 21073975 21073975))) (.spC (.spT (.lf 26597102 26597102) (.lf 28710779 29911993)) (.spT (.lf 26503390 26503390) (.lf 28598955 29800169)))))) = true) :=
  ⟨c4_B0d_sub_77, c4_B0d_sub_78, c4_B0d_sub_79, c4_B0d_bot_s1_0, c4_B0d_sub_81, c4_B0d_sub_82⟩

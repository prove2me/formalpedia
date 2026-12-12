-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P06_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:08:48.828377+00:00
-- url     : https://prove2.me/submissions/aea08764-fb8b-44b5-b9f4-509052d626c7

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_122_p0 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 421200452 451545994) (.lf 464772912 500565012)) (.spT (.lf 414657532 441477795) (.lf 457553139 489735352))) (.lf 633200866 684301560)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_122_p1 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 408660045 432795866) (.lf 451909165 479575526)) (.spT (.lf 403908184 425454258) (.lf 446654407 470817596))) (.lf 617340344 656644568)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_122 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 421200452 451545994) (.lf 464772912 500565012)) (.spT (.lf 414657532 441477795) (.lf 457553139 489735352))) (.lf 633200866 684301560)) (.spT (.spC (.spT (.lf 408660045 432795866) (.lf 451909165 479575526)) (.spT (.lf 403908184 425454258) (.lf 446654407 470817596))) (.lf 617340344 656644568))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B2b_sub_122_p0 c4_B2b_sub_122_p1)

theorem c4_B2b_sub_123 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 801403514 874556947) (.lf 884307325 969550898)) (.spT (.lf 782838181 837472962) (.lf 863821441 928579130))) (.spC (.lf 1184216261 1304137935) (.lf 1184216261 1304137935))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_124 :
    evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1479833748 1652175272) (.lf 1751769009 1981027216)) (.spT (.lf 2005864927 2294692774) (.spC (.lf 2252628537 2656000463) (.lf 2237948473 2593085903)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2b_sub_126_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17572620 17572620) (.lf 19800301 20503154)) (.spT (.lf 17558334 17558334) (.lf 19780974 20474164))) (.lf 31691385 31691385)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17544187 17544187) (.lf 19770132 20460942)) (.spT (.lf 17530178 17530178) (.lf 19760507 20441691))) (.lf 31640336 31640336)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p2 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17516307 17516307) (.lf 19742401 20418426)) (.spT (.lf 17502574 17502574) (.lf 19732761 20399146))) (.lf 31590285 31590285)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p3 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17488976 17488976) (.lf 19724071 20378449)) (.spT (.lf 17475515 17475515) (.lf 19704772 20359149))) (.lf 31541220 31541220)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p4 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17462188 17462188) (.lf 19695141 20347164)) (.spT (.lf 17448996 17448996) (.lf 19675870 20318257))) (.lf 31493133 31493133)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p5 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17435938 17435938) (.lf 19675917 20313216)) (.spT (.lf 17423012 17423012) (.lf 19656665 20293963))) (.lf 31446013 31446013)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p6 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17410220 17410220) (.lf 19656716 20281957)) (.spT (.lf 17397559 17397559) (.lf 19637483 20262724))) (.lf 31399852 31399852)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p7 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17385029 17385029) (.lf 19627950 20241214)) (.spT (.lf 17372630 17372630) (.lf 19608745 20222008))) (.lf 31354640 31354640)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p8 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17360361 17360361) (.lf 19589735 20197919)) (.spT (.lf 17348222 17348222) (.lf 19589735 20178732))) (.lf 31310368 31310368)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p9 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17336211 17336211) (.lf 19570614 20166738)) (.spT (.lf 17324329 17324329) (.lf 19570614 20147570))) (.lf 31267029 31267029)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p10 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17312574 17312574) (.lf 19561109 20135681)) (.spT (.lf 17300946 17300946) (.lf 19541969 20126111))) (.lf 31224614 31224614)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p11 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17289445 17289445) (.lf 19542006 20104552)) (.spT (.lf 17278071 17278071) (.lf 19522885 20094991))) (.lf 31183114 31183114)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p12 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17266821 17266821) (.lf 19522880 20073394)) (.spT (.lf 17255697 17255697) (.lf 19503778 20063843))) (.lf 31142522 31142522)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p13 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17244697 17244697) (.lf 19494282 20039724)) (.spT (.lf 17233821 17233821) (.lf 19484740 20020640))) (.lf 31102829 31102829)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p14 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17223068 17223068) (.lf 19475277 20008739)) (.spT (.lf 17212439 17212439) (.lf 19465745 19989673))) (.lf 31064030 31064030)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_126_p15 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17201931 17201931) (.lf 19456259 19977722)) (.spT (.lf 17191546 17191546) (.lf 19446735 19958675))) (.lf 31026115 31026115)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_126 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17572620 17572620) (.lf 19800301 20503154)) (.spT (.lf 17558334 17558334) (.lf 19780974 20474164))) (.lf 31691385 31691385)) (.spT (.spC (.spT (.lf 17544187 17544187) (.lf 19770132 20460942)) (.spT (.lf 17530178 17530178) (.lf 19760507 20441691))) (.lf 31640336 31640336))) (.spC (.spT (.spC (.spT (.lf 17516307 17516307) (.lf 19742401 20418426)) (.spT (.lf 17502574 17502574) (.lf 19732761 20399146))) (.lf 31590285 31590285)) (.spT (.spC (.spT (.lf 17488976 17488976) (.lf 19724071 20378449)) (.spT (.lf 17475515 17475515) (.lf 19704772 20359149))) (.lf 31541220 31541220)))) (.spC (.spC (.spT (.spC (.spT (.lf 17462188 17462188) (.lf 19695141 20347164)) (.spT (.lf 17448996 17448996) (.lf 19675870 20318257))) (.lf 31493133 31493133)) (.spT (.spC (.spT (.lf 17435938 17435938) (.lf 19675917 20313216)) (.spT (.lf 17423012 17423012) (.lf 19656665 20293963))) (.lf 31446013 31446013))) (.spC (.spT (.spC (.spT (.lf 17410220 17410220) (.lf 19656716 20281957)) (.spT (.lf 17397559 17397559) (.lf 19637483 20262724))) (.lf 31399852 31399852)) (.spT (.spC (.spT (.lf 17385029 17385029) (.lf 19627950 20241214)) (.spT (.lf 17372630 17372630) (.lf 19608745 20222008))) (.lf 31354640 31354640))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17360361 17360361) (.lf 19589735 20197919)) (.spT (.lf 17348222 17348222) (.lf 19589735 20178732))) (.lf 31310368 31310368)) (.spT (.spC (.spT (.lf 17336211 17336211) (.lf 19570614 20166738)) (.spT (.lf 17324329 17324329) (.lf 19570614 20147570))) (.lf 31267029 31267029))) (.spC (.spT (.spC (.spT (.lf 17312574 17312574) (.lf 19561109 20135681)) (.spT (.lf 17300946 17300946) (.lf 19541969 20126111))) (.lf 31224614 31224614)) (.spT (.spC (.spT (.lf 17289445 17289445) (.lf 19542006 20104552)) (.spT (.lf 17278071 17278071) (.lf 19522885 20094991))) (.lf 31183114 31183114)))) (.spC (.spC (.spT (.spC (.spT (.lf 17266821 17266821) (.lf 19522880 20073394)) (.spT (.lf 17255697 17255697) (.lf 19503778 20063843))) (.lf 31142522 31142522)) (.spT (.spC (.spT (.lf 17244697 17244697) (.lf 19494282 20039724)) (.spT (.lf 17233821 17233821) (.lf 19484740 20020640))) (.lf 31102829 31102829))) (.spC (.spT (.spC (.spT (.lf 17223068 17223068) (.lf 19475277 20008739)) (.spT (.lf 17212439 17212439) (.lf 19465745 19989673))) (.lf 31064030 31064030)) (.spT (.spC (.spT (.lf 17201931 17201931) (.lf 19456259 19977722)) (.spT (.lf 17191546 17191546) (.lf 19446735 19958675))) (.lf 31026115 31026115)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B2b_sub_126_p0 c4_B2b_sub_126_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B2b_sub_126_p2 c4_B2b_sub_126_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B2b_sub_126_p4 c4_B2b_sub_126_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B2b_sub_126_p6 c4_B2b_sub_126_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B2b_sub_126_p8 c4_B2b_sub_126_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B2b_sub_126_p10 c4_B2b_sub_126_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B2b_sub_126_p12 c4_B2b_sub_126_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B2b_sub_126_p14 c4_B2b_sub_126_p15))))

private theorem c4_B2b_sub_127_p0 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17181282 17181282) (.lf 19437695 19946988)) (.spT (.lf 17171139 17171139) (.lf 19428181 19927960))) (.lf 30989079 30989079)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p1 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17161117 17161117) (.lf 19418722 19925551)) (.spT (.lf 17151214 17151214) (.lf 19409217 19916046))) (.lf 30952914 30952914)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p2 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17141432 17141432) (.lf 19416670 19901357)) (.spT (.lf 17131768 17131768) (.lf 19397764 19882451))) (.lf 30917614 30917614)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p3 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17122223 17122223) (.lf 19397718 19870442)) (.spT (.lf 17112796 17112796) (.lf 19378830 19851555))) (.lf 30883172 30883172)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p4 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17103487 17103487) (.lf 19378779 19839565)) (.spT (.lf 17094295 17094295) (.lf 19369345 19830130))) (.lf 30849581 30849581)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p5 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17085221 17085221) (.lf 19350457 19806015)) (.spT (.lf 17076263 17076263) (.lf 19350457 19796585))) (.lf 30816836 30816836)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p6 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17067421 17067421) (.lf 19350411 19794041)) (.spT (.lf 17058695 17058695) (.lf 19331569 19775199))) (.lf 30784931 30784931)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p7 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17050084 17050084) (.lf 19331551 19763184)) (.spT (.lf 17041588 17041588) (.lf 19322135 19744352))) (.lf 30753860 30753860)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p8 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17033206 17033206) (.lf 19321987 19741545)) (.spT (.lf 17024939 17024939) (.lf 19303173 19722731))) (.lf 30723616 30723616)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p9 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17016786 17016786) (.lf 19312557 19720136)) (.spT (.lf 17008746 17008746) (.lf 19293752 19701331))) (.lf 30694196 30694196)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p10 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17000819 17000819) (.lf 19293715 19689384)) (.spT (.lf 16993005 16993005) (.lf 19274929 19670597))) (.lf 30665593 30665593)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p11 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16985303 16985303) (.lf 19284295 19667996)) (.spT (.lf 16977714 16977714) (.lf 19265517 19649218))) (.lf 30637802 30637802)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p12 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16970236 16970236) (.lf 19266616 19645130)) (.spT (.lf 16962869 16962869) (.lf 19257208 19626315))) (.lf 30610819 30610819)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p13 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16955614 16955614) (.lf 19257208 19623757)) (.spT (.lf 16948469 16948469) (.lf 19247805 19604952))) (.lf 30584638 30584638)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p14 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16941435 16941435) (.lf 19247815 19602405)) (.spT (.lf 16934511 16934511) (.lf 19238416 19583608))) (.lf 30559256 30559256)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_127_p15 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16927696 16927696) (.lf 19238416 19581106)) (.spT (.lf 16920991 16920991) (.lf 19229027 19562328))) (.lf 30534667 30534667)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_127 :
    evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17181282 17181282) (.lf 19437695 19946988)) (.spT (.lf 17171139 17171139) (.lf 19428181 19927960))) (.lf 30989079 30989079)) (.spT (.spC (.spT (.lf 17161117 17161117) (.lf 19418722 19925551)) (.spT (.lf 17151214 17151214) (.lf 19409217 19916046))) (.lf 30952914 30952914))) (.spC (.spT (.spC (.spT (.lf 17141432 17141432) (.lf 19416670 19901357)) (.spT (.lf 17131768 17131768) (.lf 19397764 19882451))) (.lf 30917614 30917614)) (.spT (.spC (.spT (.lf 17122223 17122223) (.lf 19397718 19870442)) (.spT (.lf 17112796 17112796) (.lf 19378830 19851555))) (.lf 30883172 30883172)))) (.spC (.spC (.spT (.spC (.spT (.lf 17103487 17103487) (.lf 19378779 19839565)) (.spT (.lf 17094295 17094295) (.lf 19369345 19830130))) (.lf 30849581 30849581)) (.spT (.spC (.spT (.lf 17085221 17085221) (.lf 19350457 19806015)) (.spT (.lf 17076263 17076263) (.lf 19350457 19796585))) (.lf 30816836 30816836))) (.spC (.spT (.spC (.spT (.lf 17067421 17067421) (.lf 19350411 19794041)) (.spT (.lf 17058695 17058695) (.lf 19331569 19775199))) (.lf 30784931 30784931)) (.spT (.spC (.spT (.lf 17050084 17050084) (.lf 19331551 19763184)) (.spT (.lf 17041588 17041588) (.lf 19322135 19744352))) (.lf 30753860 30753860))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17033206 17033206) (.lf 19321987 19741545)) (.spT (.lf 17024939 17024939) (.lf 19303173 19722731))) (.lf 30723616 30723616)) (.spT (.spC (.spT (.lf 17016786 17016786) (.lf 19312557 19720136)) (.spT (.lf 17008746 17008746) (.lf 19293752 19701331))) (.lf 30694196 30694196))) (.spC (.spT (.spC (.spT (.lf 17000819 17000819) (.lf 19293715 19689384)) (.spT (.lf 16993005 16993005) (.lf 19274929 19670597))) (.lf 30665593 30665593)) (.spT (.spC (.spT (.lf 16985303 16985303) (.lf 19284295 19667996)) (.spT (.lf 16977714 16977714) (.lf 19265517 19649218))) (.lf 30637802 30637802)))) (.spC (.spC (.spT (.spC (.spT (.lf 16970236 16970236) (.lf 19266616 19645130)) (.spT (.lf 16962869 16962869) (.lf 19257208 19626315))) (.lf 30610819 30610819)) (.spT (.spC (.spT (.lf 16955614 16955614) (.lf 19257208 19623757)) (.spT (.lf 16948469 16948469) (.lf 19247805 19604952))) (.lf 30584638 30584638))) (.spC (.spT (.spC (.spT (.lf 16941435 16941435) (.lf 19247815 19602405)) (.spT (.lf 16934511 16934511) (.lf 19238416 19583608))) (.lf 30559256 30559256)) (.spT (.spC (.spT (.lf 16927696 16927696) (.lf 19238416 19581106)) (.spT (.lf 16920991 16920991) (.lf 19229027 19562328))) (.lf 30534667 30534667)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B2b_sub_127_p0 c4_B2b_sub_127_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B2b_sub_127_p2 c4_B2b_sub_127_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B2b_sub_127_p4 c4_B2b_sub_127_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B2b_sub_127_p6 c4_B2b_sub_127_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B2b_sub_127_p8 c4_B2b_sub_127_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B2b_sub_127_p10 c4_B2b_sub_127_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B2b_sub_127_p12 c4_B2b_sub_127_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B2b_sub_127_p14 c4_B2b_sub_127_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 421200452 451545994) (.lf 464772912 500565012)) (.spT (.lf 414657532 441477795) (.lf 457553139 489735352))) (.lf 633200866 684301560)) (.spT (.spC (.spT (.lf 408660045 432795866) (.lf 451909165 479575526)) (.spT (.lf 403908184 425454258) (.lf 446654407 470817596))) (.lf 617340344 656644568))) = true) ∧
    (evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 801403514 874556947) (.lf 884307325 969550898)) (.spT (.lf 782838181 837472962) (.lf 863821441 928579130))) (.spC (.lf 1184216261 1304137935) (.lf 1184216261 1304137935))) = true) ∧
    (evalC4Tree fn4_B2b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1479833748 1652175272) (.lf 1751769009 1981027216)) (.spT (.lf 2005864927 2294692774) (.spC (.lf 2252628537 2656000463) (.lf 2237948473 2593085903)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17572620 17572620) (.lf 19800301 20503154)) (.spT (.lf 17558334 17558334) (.lf 19780974 20474164))) (.lf 31691385 31691385)) (.spT (.spC (.spT (.lf 17544187 17544187) (.lf 19770132 20460942)) (.spT (.lf 17530178 17530178) (.lf 19760507 20441691))) (.lf 31640336 31640336))) (.spC (.spT (.spC (.spT (.lf 17516307 17516307) (.lf 19742401 20418426)) (.spT (.lf 17502574 17502574) (.lf 19732761 20399146))) (.lf 31590285 31590285)) (.spT (.spC (.spT (.lf 17488976 17488976) (.lf 19724071 20378449)) (.spT (.lf 17475515 17475515) (.lf 19704772 20359149))) (.lf 31541220 31541220)))) (.spC (.spC (.spT (.spC (.spT (.lf 17462188 17462188) (.lf 19695141 20347164)) (.spT (.lf 17448996 17448996) (.lf 19675870 20318257))) (.lf 31493133 31493133)) (.spT (.spC (.spT (.lf 17435938 17435938) (.lf 19675917 20313216)) (.spT (.lf 17423012 17423012) (.lf 19656665 20293963))) (.lf 31446013 31446013))) (.spC (.spT (.spC (.spT (.lf 17410220 17410220) (.lf 19656716 20281957)) (.spT (.lf 17397559 17397559) (.lf 19637483 20262724))) (.lf 31399852 31399852)) (.spT (.spC (.spT (.lf 17385029 17385029) (.lf 19627950 20241214)) (.spT (.lf 17372630 17372630) (.lf 19608745 20222008))) (.lf 31354640 31354640))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17360361 17360361) (.lf 19589735 20197919)) (.spT (.lf 17348222 17348222) (.lf 19589735 20178732))) (.lf 31310368 31310368)) (.spT (.spC (.spT (.lf 17336211 17336211) (.lf 19570614 20166738)) (.spT (.lf 17324329 17324329) (.lf 19570614 20147570))) (.lf 31267029 31267029))) (.spC (.spT (.spC (.spT (.lf 17312574 17312574) (.lf 19561109 20135681)) (.spT (.lf 17300946 17300946) (.lf 19541969 20126111))) (.lf 31224614 31224614)) (.spT (.spC (.spT (.lf 17289445 17289445) (.lf 19542006 20104552)) (.spT (.lf 17278071 17278071) (.lf 19522885 20094991))) (.lf 31183114 31183114)))) (.spC (.spC (.spT (.spC (.spT (.lf 17266821 17266821) (.lf 19522880 20073394)) (.spT (.lf 17255697 17255697) (.lf 19503778 20063843))) (.lf 31142522 31142522)) (.spT (.spC (.spT (.lf 17244697 17244697) (.lf 19494282 20039724)) (.spT (.lf 17233821 17233821) (.lf 19484740 20020640))) (.lf 31102829 31102829))) (.spC (.spT (.spC (.spT (.lf 17223068 17223068) (.lf 19475277 20008739)) (.spT (.lf 17212439 17212439) (.lf 19465745 19989673))) (.lf 31064030 31064030)) (.spT (.spC (.spT (.lf 17201931 17201931) (.lf 19456259 19977722)) (.spT (.lf 17191546 17191546) (.lf 19446735 19958675))) (.lf 31026115 31026115)))))) = true) ∧
    (evalC4Tree fn4_B2b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17181282 17181282) (.lf 19437695 19946988)) (.spT (.lf 17171139 17171139) (.lf 19428181 19927960))) (.lf 30989079 30989079)) (.spT (.spC (.spT (.lf 17161117 17161117) (.lf 19418722 19925551)) (.spT (.lf 17151214 17151214) (.lf 19409217 19916046))) (.lf 30952914 30952914))) (.spC (.spT (.spC (.spT (.lf 17141432 17141432) (.lf 19416670 19901357)) (.spT (.lf 17131768 17131768) (.lf 19397764 19882451))) (.lf 30917614 30917614)) (.spT (.spC (.spT (.lf 17122223 17122223) (.lf 19397718 19870442)) (.spT (.lf 17112796 17112796) (.lf 19378830 19851555))) (.lf 30883172 30883172)))) (.spC (.spC (.spT (.spC (.spT (.lf 17103487 17103487) (.lf 19378779 19839565)) (.spT (.lf 17094295 17094295) (.lf 19369345 19830130))) (.lf 30849581 30849581)) (.spT (.spC (.spT (.lf 17085221 17085221) (.lf 19350457 19806015)) (.spT (.lf 17076263 17076263) (.lf 19350457 19796585))) (.lf 30816836 30816836))) (.spC (.spT (.spC (.spT (.lf 17067421 17067421) (.lf 19350411 19794041)) (.spT (.lf 17058695 17058695) (.lf 19331569 19775199))) (.lf 30784931 30784931)) (.spT (.spC (.spT (.lf 17050084 17050084) (.lf 19331551 19763184)) (.spT (.lf 17041588 17041588) (.lf 19322135 19744352))) (.lf 30753860 30753860))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17033206 17033206) (.lf 19321987 19741545)) (.spT (.lf 17024939 17024939) (.lf 19303173 19722731))) (.lf 30723616 30723616)) (.spT (.spC (.spT (.lf 17016786 17016786) (.lf 19312557 19720136)) (.spT (.lf 17008746 17008746) (.lf 19293752 19701331))) (.lf 30694196 30694196))) (.spC (.spT (.spC (.spT (.lf 17000819 17000819) (.lf 19293715 19689384)) (.spT (.lf 16993005 16993005) (.lf 19274929 19670597))) (.lf 30665593 30665593)) (.spT (.spC (.spT (.lf 16985303 16985303) (.lf 19284295 19667996)) (.spT (.lf 16977714 16977714) (.lf 19265517 19649218))) (.lf 30637802 30637802)))) (.spC (.spC (.spT (.spC (.spT (.lf 16970236 16970236) (.lf 19266616 19645130)) (.spT (.lf 16962869 16962869) (.lf 19257208 19626315))) (.lf 30610819 30610819)) (.spT (.spC (.spT (.lf 16955614 16955614) (.lf 19257208 19623757)) (.spT (.lf 16948469 16948469) (.lf 19247805 19604952))) (.lf 30584638 30584638))) (.spC (.spT (.spC (.spT (.lf 16941435 16941435) (.lf 19247815 19602405)) (.spT (.lf 16934511 16934511) (.lf 19238416 19583608))) (.lf 30559256 30559256)) (.spT (.spC (.spT (.lf 16927696 16927696) (.lf 19238416 19581106)) (.spT (.lf 16920991 16920991) (.lf 19229027 19562328))) (.lf 30534667 30534667)))))) = true) :=
  ⟨c4_B2b_sub_122, c4_B2b_sub_123, c4_B2b_sub_124, c4_B2b_bot_s2_1, c4_B2b_sub_126, c4_B2b_sub_127⟩

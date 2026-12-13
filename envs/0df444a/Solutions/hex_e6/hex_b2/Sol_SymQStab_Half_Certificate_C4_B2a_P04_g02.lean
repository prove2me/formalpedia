-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:51.699876+00:00
-- url     : https://prove2.me/submissions/8e417eac-99bb-4bf3-ad93-160822da0318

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_83_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37004402 37004402) (.lf 39503544 44511827)) (.spT (.lf 36886376 36886376) (.lf 39426464 44396207))) (.spC (.spT (.lf 36771362 36771362) (.lf 39311220 44242459)) (.spT (.lf 36659269 36659269) (.lf 39215339 44089050)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_83_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36550016 36550016) (.lf 39100279 43974026)) (.spT (.lf 36443519 36443519) (.lf 39023986 43821440))) (.spC (.spT (.lf 36339701 36339701) (.lf 38929037 43707575)) (.spT (.lf 36238488 36238488) (.lf 38834088 43574647)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_83_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36139805 36139805) (.lf 38740381 43443360)) (.spT (.lf 36043585 36043585) (.lf 38664790 43329973))) (.spC (.spT (.lf 35949760 35949760) (.lf 38570394 43216845)) (.spT (.lf 35858266 35858266) (.lf 38495171 43122817)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_83_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35769040 35769040) (.lf 38420167 43009980)) (.spT (.lf 35682023 35682023) (.lf 38326505 42897586))) (.spC (.spT (.lf 35597156 35597156) (.lf 38251576 42803851)) (.spT (.lf 35514385 35514385) (.lf 38195598 42691895)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_83_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35433654 35433654) (.lf 38122744 42600852)) (.spT (.lf 35354913 35354913) (.lf 38048359 42507869))) (.spC (.spT (.lf 35278112 35278112) (.lf 37992642 42396472)) (.spT (.lf 35203201 35203201) (.lf 37918546 42303852)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_83_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35130135 35130135) (.lf 37863118 42229999)) (.spT (.lf 35058868 35058868) (.lf 37807708 42137650))) (.spC (.spT (.lf 34989356 34989356) (.lf 37733892 42026975)) (.spT (.lf 34921558 34921558) (.lf 37678672 41953348)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_83_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34855432 34855432) (.lf 37623555 41880074)) (.spT (.lf 34790939 34790939) (.lf 37568496 41806662))) (.spC (.spT (.lf 34728041 34728041) (.lf 37513509 41715005)) (.spT (.lf 34666700 34666700) (.lf 37476875 41660053)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_83_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34606882 34606882) (.lf 37422119 41568771)) (.spT (.lf 34548551 34548551) (.lf 37367355 41495752))) (.spC (.spT (.lf 34491674 34491674) (.lf 37330846 41440979)) (.spT (.lf 34436218 34436218) (.lf 37276189 41368103)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_83 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37004402 37004402) (.lf 39503544 44511827)) (.spT (.lf 36886376 36886376) (.lf 39426464 44396207))) (.spC (.spT (.lf 36771362 36771362) (.lf 39311220 44242459)) (.spT (.lf 36659269 36659269) (.lf 39215339 44089050)))) (.spC (.spC (.spT (.lf 36550016 36550016) (.lf 39100279 43974026)) (.spT (.lf 36443519 36443519) (.lf 39023986 43821440))) (.spC (.spT (.lf 36339701 36339701) (.lf 38929037 43707575)) (.spT (.lf 36238488 36238488) (.lf 38834088 43574647))))) (.spC (.spC (.spC (.spT (.lf 36139805 36139805) (.lf 38740381 43443360)) (.spT (.lf 36043585 36043585) (.lf 38664790 43329973))) (.spC (.spT (.lf 35949760 35949760) (.lf 38570394 43216845)) (.spT (.lf 35858266 35858266) (.lf 38495171 43122817)))) (.spC (.spC (.spT (.lf 35769040 35769040) (.lf 38420167 43009980)) (.spT (.lf 35682023 35682023) (.lf 38326505 42897586))) (.spC (.spT (.lf 35597156 35597156) (.lf 38251576 42803851)) (.spT (.lf 35514385 35514385) (.lf 38195598 42691895)))))) (.spC (.spC (.spC (.spC (.spT (.lf 35433654 35433654) (.lf 38122744 42600852)) (.spT (.lf 35354913 35354913) (.lf 38048359 42507869))) (.spC (.spT (.lf 35278112 35278112) (.lf 37992642 42396472)) (.spT (.lf 35203201 35203201) (.lf 37918546 42303852)))) (.spC (.spC (.spT (.lf 35130135 35130135) (.lf 37863118 42229999)) (.spT (.lf 35058868 35058868) (.lf 37807708 42137650))) (.spC (.spT (.lf 34989356 34989356) (.lf 37733892 42026975)) (.spT (.lf 34921558 34921558) (.lf 37678672 41953348))))) (.spC (.spC (.spC (.spT (.lf 34855432 34855432) (.lf 37623555 41880074)) (.spT (.lf 34790939 34790939) (.lf 37568496 41806662))) (.spC (.spT (.lf 34728041 34728041) (.lf 37513509 41715005)) (.spT (.lf 34666700 34666700) (.lf 37476875 41660053)))) (.spC (.spC (.spT (.lf 34606882 34606882) (.lf 37422119 41568771)) (.spT (.lf 34548551 34548551) (.lf 37367355 41495752))) (.spC (.spT (.lf 34491674 34491674) (.lf 37330846 41440979)) (.spT (.lf 34436218 34436218) (.lf 37276189 41368103))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B2a_sub_83_p0 c4_B2a_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B2a_sub_83_p2 c4_B2a_sub_83_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B2a_sub_83_p4 c4_B2a_sub_83_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B2a_sub_83_p6 c4_B2a_sub_83_p7)))

private theorem c4_B2a_sub_84_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67609083 75585631) (.lf 78316404 87516646)) (.spT (.lf 66887045 74724590) (.lf 77480016 86528186))) (.spC (.spT (.lf 66025469 73726548) (.lf 76655420 85703957)) (.spT (.lf 65404962 73195348) (.lf 75763214 84737400)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_84_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64771454 72573307) (.lf 75029377 84003563)) (.spT (.lf 64141994 71955239) (.lf 74300228 83274415))) (.spC (.spT (.lf 63436265 71115833) (.lf 73649359 82623546)) (.spT (.lf 62850604 70542125) (.lf 72969409 81943595)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_84_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 62108075 69735209) (.lf 72601221 81646347)) (.spT (.lf 61735413 69374266) (.lf 72001211 81046337))) (.spC (.spT (.lf 61364769 69015242) (.lf 71406277 80451403)) (.spT (.lf 60887222 68548548) (.lf 86566503 86566503)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_84_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60594125 68331044) (.lf 70509527 79623585)) (.spT (.lf 60151832 67898803) (.lf 85619876 85619876))) (.spC (.spT (.lf 59771985 67527588) (.lf 85188608 85188608)) (.spT (.lf 59451882 67248622) (.lf 84783068 84783068)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_84_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58943400 66626732) (.lf 84401705 84401705)) (.spT (.lf 58923988 66278886) (.lf 84043093 84043093))) (.spC (.spT (.lf 58723567 66183684) (.lf 83705918 83705918)) (.spT (.lf 58257131 65621852) (.lf 83388967 83388967)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_84_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58086837 65322110) (.lf 83091121 83091121)) (.spT (.lf 57916992 65023783) (.lf 82811341 82811341))) (.spC (.spT (.lf 57719144 64764304) (.lf 82548666 82548666)) (.spT (.lf 57606521 64522603) (.lf 82302203 82302203)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_84_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57414709 64271752) (.lf 82071123 82071123)) (.spT (.lf 57041024 64031325) (.lf 81854653 81854653))) (.spC (.spT (.lf 56929724 63856717) (.lf 81652074 81652074)) (.spT (.lf 56818642 63682450) (.lf 81462715 81462715)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_84_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56707774 63443425) (.lf 81285948 81285948)) (.spT (.lf 56597125 63269838) (.lf 81121188 81121188))) (.spC (.spT (.lf 56486799 63096758) (.lf 80967885 80967885)) (.spT (.lf 56431636 62977829) (.lf 80825526 80825526)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_84 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 67609083 75585631) (.lf 78316404 87516646)) (.spT (.lf 66887045 74724590) (.lf 77480016 86528186))) (.spC (.spT (.lf 66025469 73726548) (.lf 76655420 85703957)) (.spT (.lf 65404962 73195348) (.lf 75763214 84737400)))) (.spC (.spC (.spT (.lf 64771454 72573307) (.lf 75029377 84003563)) (.spT (.lf 64141994 71955239) (.lf 74300228 83274415))) (.spC (.spT (.lf 63436265 71115833) (.lf 73649359 82623546)) (.spT (.lf 62850604 70542125) (.lf 72969409 81943595))))) (.spC (.spC (.spC (.spT (.lf 62108075 69735209) (.lf 72601221 81646347)) (.spT (.lf 61735413 69374266) (.lf 72001211 81046337))) (.spC (.spT (.lf 61364769 69015242) (.lf 71406277 80451403)) (.spT (.lf 60887222 68548548) (.lf 86566503 86566503)))) (.spC (.spC (.spT (.lf 60594125 68331044) (.lf 70509527 79623585)) (.spT (.lf 60151832 67898803) (.lf 85619876 85619876))) (.spC (.spT (.lf 59771985 67527588) (.lf 85188608 85188608)) (.spT (.lf 59451882 67248622) (.lf 84783068 84783068)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58943400 66626732) (.lf 84401705 84401705)) (.spT (.lf 58923988 66278886) (.lf 84043093 84043093))) (.spC (.spT (.lf 58723567 66183684) (.lf 83705918 83705918)) (.spT (.lf 58257131 65621852) (.lf 83388967 83388967)))) (.spC (.spC (.spT (.lf 58086837 65322110) (.lf 83091121 83091121)) (.spT (.lf 57916992 65023783) (.lf 82811341 82811341))) (.spC (.spT (.lf 57719144 64764304) (.lf 82548666 82548666)) (.spT (.lf 57606521 64522603) (.lf 82302203 82302203))))) (.spC (.spC (.spC (.spT (.lf 57414709 64271752) (.lf 82071123 82071123)) (.spT (.lf 57041024 64031325) (.lf 81854653 81854653))) (.spC (.spT (.lf 56929724 63856717) (.lf 81652074 81652074)) (.spT (.lf 56818642 63682450) (.lf 81462715 81462715)))) (.spC (.spC (.spT (.lf 56707774 63443425) (.lf 81285948 81285948)) (.spT (.lf 56597125 63269838) (.lf 81121188 81121188))) (.spC (.spT (.lf 56486799 63096758) (.lf 80967885 80967885)) (.spT (.lf 56431636 62977829) (.lf 80825526 80825526))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B2a_sub_84_p0 c4_B2a_sub_84_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B2a_sub_84_p2 c4_B2a_sub_84_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B2a_sub_84_p4 c4_B2a_sub_84_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B2a_sub_84_p6 c4_B2a_sub_84_p7)))

private theorem c4_B2a_sub_85_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 120530148 135637767) (.lf 119941622 134813831)) (.lf 162549832 184292139)) (.spT (.spC (.lf 117884631 132770451) (.lf 117769509 132194842)) (.lf 170921246 170921246))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 116062452 130659095) (.spT (.lf 112345577 112345577) (.lf 115835768 130319068))) (.lf 168234139 168234139)) (.spT (.spC (.lf 114319266 129022412) (.spT (.lf 110712299 110712299) (.lf 113928527 128408393))) (.lf 165894344 165894344))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 112168445 126455833) (.lf 112168445 126455833)) (.lf 163851868 163851868)) (.spT (.spC (.lf 110644565 125038786) (.lf 110644565 125038786)) (.lf 162065953 162065953))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 109918429 124474156) (.spT (.lf 106912419 106912419) (.lf 109435389 124098459))) (.lf 160503037 160503037)) (.spT (.spC (.lf 108692374 123344889) (.spT (.lf 105936748 105936748) (.lf 108373940 123132600))) (.lf 159135236 159135236))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105493571 105493571) (.lf 107871321 122704025)) (.spT (.lf 105077820 105077820) (.lf 107503159 122125486))) (.lf 157939193 157939193)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104687913 104687913) (.lf 107188821 121667731)) (.spT (.lf 104322387 104322387) (.lf 106875098 121144859))) (.lf 156895197 156895197)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103979889 103979889) (.lf 106562081 120718884)) (.spT (.lf 103659170 103659170) (.lf 106353952 120250594))) (.lf 155986500 155986500)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103359069 103359069) (.lf 106070608 119895176)) (.spT (.lf 103078510 103078510) (.lf 105864245 119482450))) (.lf 155198785 155198785)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102816494 102816494) (.lf 105658061 119126323)) (.spT (.lf 102572088 102572088) (.lf 105503891 118817982))) (.lf 154519739 154519739)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102344427 102344427) (.lf 105348818 118511268)) (.spT (.lf 102132701 102132701) (.lf 105143859 118203830))) (.lf 153938717 153938717)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101936155 101936155) (.lf 104990640 117934476)) (.spT (.lf 101754081 101754081) (.lf 104888409 117627785))) (.lf 153446473 153446473)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_85_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101585819 101585819) (.lf 104734839 117379727)) (.spT (.lf 101430751 101430751) (.lf 104632758 117175566))) (.lf 153034935 153034935)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_85 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 120530148 135637767) (.lf 119941622 134813831)) (.lf 162549832 184292139)) (.spT (.spC (.lf 117884631 132770451) (.lf 117769509 132194842)) (.lf 170921246 170921246))) (.spC (.spT (.spC (.lf 116062452 130659095) (.spT (.lf 112345577 112345577) (.lf 115835768 130319068))) (.lf 168234139 168234139)) (.spT (.spC (.lf 114319266 129022412) (.spT (.lf 110712299 110712299) (.lf 113928527 128408393))) (.lf 165894344 165894344)))) (.spC (.spC (.spT (.spC (.lf 112168445 126455833) (.lf 112168445 126455833)) (.lf 163851868 163851868)) (.spT (.spC (.lf 110644565 125038786) (.lf 110644565 125038786)) (.lf 162065953 162065953))) (.spC (.spT (.spC (.lf 109918429 124474156) (.spT (.lf 106912419 106912419) (.lf 109435389 124098459))) (.lf 160503037 160503037)) (.spT (.spC (.lf 108692374 123344889) (.spT (.lf 105936748 105936748) (.lf 108373940 123132600))) (.lf 159135236 159135236))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105493571 105493571) (.lf 107871321 122704025)) (.spT (.lf 105077820 105077820) (.lf 107503159 122125486))) (.lf 157939193 157939193)) (.spT (.spC (.spT (.lf 104687913 104687913) (.lf 107188821 121667731)) (.spT (.lf 104322387 104322387) (.lf 106875098 121144859))) (.lf 156895197 156895197))) (.spC (.spT (.spC (.spT (.lf 103979889 103979889) (.lf 106562081 120718884)) (.spT (.lf 103659170 103659170) (.lf 106353952 120250594))) (.lf 155986500 155986500)) (.spT (.spC (.spT (.lf 103359069 103359069) (.lf 106070608 119895176)) (.spT (.lf 103078510 103078510) (.lf 105864245 119482450))) (.lf 155198785 155198785)))) (.spC (.spC (.spT (.spC (.spT (.lf 102816494 102816494) (.lf 105658061 119126323)) (.spT (.lf 102572088 102572088) (.lf 105503891 118817982))) (.lf 154519739 154519739)) (.spT (.spC (.spT (.lf 102344427 102344427) (.lf 105348818 118511268)) (.spT (.lf 102132701 102132701) (.lf 105143859 118203830))) (.lf 153938717 153938717))) (.spC (.spT (.spC (.spT (.lf 101936155 101936155) (.lf 104990640 117934476)) (.spT (.lf 101754081 101754081) (.lf 104888409 117627785))) (.lf 153446473 153446473)) (.spT (.spC (.spT (.lf 101585819 101585819) (.lf 104734839 117379727)) (.spT (.lf 101430751 101430751) (.lf 104632758 117175566))) (.lf 153034935 153034935)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B2a_sub_85_p0 c4_B2a_sub_85_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B2a_sub_85_p2 c4_B2a_sub_85_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B2a_sub_85_p4 c4_B2a_sub_85_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B2a_sub_85_p6 c4_B2a_sub_85_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B2a_sub_85_p8 c4_B2a_sub_85_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B2a_sub_85_p10 c4_B2a_sub_85_p11))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37004402 37004402) (.lf 39503544 44511827)) (.spT (.lf 36886376 36886376) (.lf 39426464 44396207))) (.spC (.spT (.lf 36771362 36771362) (.lf 39311220 44242459)) (.spT (.lf 36659269 36659269) (.lf 39215339 44089050)))) (.spC (.spC (.spT (.lf 36550016 36550016) (.lf 39100279 43974026)) (.spT (.lf 36443519 36443519) (.lf 39023986 43821440))) (.spC (.spT (.lf 36339701 36339701) (.lf 38929037 43707575)) (.spT (.lf 36238488 36238488) (.lf 38834088 43574647))))) (.spC (.spC (.spC (.spT (.lf 36139805 36139805) (.lf 38740381 43443360)) (.spT (.lf 36043585 36043585) (.lf 38664790 43329973))) (.spC (.spT (.lf 35949760 35949760) (.lf 38570394 43216845)) (.spT (.lf 35858266 35858266) (.lf 38495171 43122817)))) (.spC (.spC (.spT (.lf 35769040 35769040) (.lf 38420167 43009980)) (.spT (.lf 35682023 35682023) (.lf 38326505 42897586))) (.spC (.spT (.lf 35597156 35597156) (.lf 38251576 42803851)) (.spT (.lf 35514385 35514385) (.lf 38195598 42691895)))))) (.spC (.spC (.spC (.spC (.spT (.lf 35433654 35433654) (.lf 38122744 42600852)) (.spT (.lf 35354913 35354913) (.lf 38048359 42507869))) (.spC (.spT (.lf 35278112 35278112) (.lf 37992642 42396472)) (.spT (.lf 35203201 35203201) (.lf 37918546 42303852)))) (.spC (.spC (.spT (.lf 35130135 35130135) (.lf 37863118 42229999)) (.spT (.lf 35058868 35058868) (.lf 37807708 42137650))) (.spC (.spT (.lf 34989356 34989356) (.lf 37733892 42026975)) (.spT (.lf 34921558 34921558) (.lf 37678672 41953348))))) (.spC (.spC (.spC (.spT (.lf 34855432 34855432) (.lf 37623555 41880074)) (.spT (.lf 34790939 34790939) (.lf 37568496 41806662))) (.spC (.spT (.lf 34728041 34728041) (.lf 37513509 41715005)) (.spT (.lf 34666700 34666700) (.lf 37476875 41660053)))) (.spC (.spC (.spT (.lf 34606882 34606882) (.lf 37422119 41568771)) (.spT (.lf 34548551 34548551) (.lf 37367355 41495752))) (.spC (.spT (.lf 34491674 34491674) (.lf 37330846 41440979)) (.spT (.lf 34436218 34436218) (.lf 37276189 41368103))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 67609083 75585631) (.lf 78316404 87516646)) (.spT (.lf 66887045 74724590) (.lf 77480016 86528186))) (.spC (.spT (.lf 66025469 73726548) (.lf 76655420 85703957)) (.spT (.lf 65404962 73195348) (.lf 75763214 84737400)))) (.spC (.spC (.spT (.lf 64771454 72573307) (.lf 75029377 84003563)) (.spT (.lf 64141994 71955239) (.lf 74300228 83274415))) (.spC (.spT (.lf 63436265 71115833) (.lf 73649359 82623546)) (.spT (.lf 62850604 70542125) (.lf 72969409 81943595))))) (.spC (.spC (.spC (.spT (.lf 62108075 69735209) (.lf 72601221 81646347)) (.spT (.lf 61735413 69374266) (.lf 72001211 81046337))) (.spC (.spT (.lf 61364769 69015242) (.lf 71406277 80451403)) (.spT (.lf 60887222 68548548) (.lf 86566503 86566503)))) (.spC (.spC (.spT (.lf 60594125 68331044) (.lf 70509527 79623585)) (.spT (.lf 60151832 67898803) (.lf 85619876 85619876))) (.spC (.spT (.lf 59771985 67527588) (.lf 85188608 85188608)) (.spT (.lf 59451882 67248622) (.lf 84783068 84783068)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58943400 66626732) (.lf 84401705 84401705)) (.spT (.lf 58923988 66278886) (.lf 84043093 84043093))) (.spC (.spT (.lf 58723567 66183684) (.lf 83705918 83705918)) (.spT (.lf 58257131 65621852) (.lf 83388967 83388967)))) (.spC (.spC (.spT (.lf 58086837 65322110) (.lf 83091121 83091121)) (.spT (.lf 57916992 65023783) (.lf 82811341 82811341))) (.spC (.spT (.lf 57719144 64764304) (.lf 82548666 82548666)) (.spT (.lf 57606521 64522603) (.lf 82302203 82302203))))) (.spC (.spC (.spC (.spT (.lf 57414709 64271752) (.lf 82071123 82071123)) (.spT (.lf 57041024 64031325) (.lf 81854653 81854653))) (.spC (.spT (.lf 56929724 63856717) (.lf 81652074 81652074)) (.spT (.lf 56818642 63682450) (.lf 81462715 81462715)))) (.spC (.spC (.spT (.lf 56707774 63443425) (.lf 81285948 81285948)) (.spT (.lf 56597125 63269838) (.lf 81121188 81121188))) (.spC (.spT (.lf 56486799 63096758) (.lf 80967885 80967885)) (.spT (.lf 56431636 62977829) (.lf 80825526 80825526))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 120530148 135637767) (.lf 119941622 134813831)) (.lf 162549832 184292139)) (.spT (.spC (.lf 117884631 132770451) (.lf 117769509 132194842)) (.lf 170921246 170921246))) (.spC (.spT (.spC (.lf 116062452 130659095) (.spT (.lf 112345577 112345577) (.lf 115835768 130319068))) (.lf 168234139 168234139)) (.spT (.spC (.lf 114319266 129022412) (.spT (.lf 110712299 110712299) (.lf 113928527 128408393))) (.lf 165894344 165894344)))) (.spC (.spC (.spT (.spC (.lf 112168445 126455833) (.lf 112168445 126455833)) (.lf 163851868 163851868)) (.spT (.spC (.lf 110644565 125038786) (.lf 110644565 125038786)) (.lf 162065953 162065953))) (.spC (.spT (.spC (.lf 109918429 124474156) (.spT (.lf 106912419 106912419) (.lf 109435389 124098459))) (.lf 160503037 160503037)) (.spT (.spC (.lf 108692374 123344889) (.spT (.lf 105936748 105936748) (.lf 108373940 123132600))) (.lf 159135236 159135236))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105493571 105493571) (.lf 107871321 122704025)) (.spT (.lf 105077820 105077820) (.lf 107503159 122125486))) (.lf 157939193 157939193)) (.spT (.spC (.spT (.lf 104687913 104687913) (.lf 107188821 121667731)) (.spT (.lf 104322387 104322387) (.lf 106875098 121144859))) (.lf 156895197 156895197))) (.spC (.spT (.spC (.spT (.lf 103979889 103979889) (.lf 106562081 120718884)) (.spT (.lf 103659170 103659170) (.lf 106353952 120250594))) (.lf 155986500 155986500)) (.spT (.spC (.spT (.lf 103359069 103359069) (.lf 106070608 119895176)) (.spT (.lf 103078510 103078510) (.lf 105864245 119482450))) (.lf 155198785 155198785)))) (.spC (.spC (.spT (.spC (.spT (.lf 102816494 102816494) (.lf 105658061 119126323)) (.spT (.lf 102572088 102572088) (.lf 105503891 118817982))) (.lf 154519739 154519739)) (.spT (.spC (.spT (.lf 102344427 102344427) (.lf 105348818 118511268)) (.spT (.lf 102132701 102132701) (.lf 105143859 118203830))) (.lf 153938717 153938717))) (.spC (.spT (.spC (.spT (.lf 101936155 101936155) (.lf 104990640 117934476)) (.spT (.lf 101754081 101754081) (.lf 104888409 117627785))) (.lf 153446473 153446473)) (.spT (.spC (.spT (.lf 101585819 101585819) (.lf 104734839 117379727)) (.spT (.lf 101430751 101430751) (.lf 104632758 117175566))) (.lf 153034935 153034935)))))) = true) :=
  ⟨c4_B2a_sub_83, c4_B2a_sub_84, c4_B2a_sub_85⟩

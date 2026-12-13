-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:56.05348+00:00
-- url     : https://prove2.me/submissions/f22aaed3-3615-44e6-aa2d-dbe2d48f8841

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

private theorem c4_B2a_sub_39_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34466699 34466699) (.lf 36601111 41901625)) (.spT (.lf 34413389 34413389) (.lf 36565386 41848036))) (.spC (.spT (.lf 34361671 34361671) (.lf 36529695 41794500)) (.spT (.lf 34311497 34311497) (.lf 36494038 41741016)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_39_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34262818 34262818) (.lf 36458417 41687549)) (.spT (.lf 34215589 34215589) (.lf 36422830 41634169))) (.spC (.spT (.lf 34169765 34169765) (.lf 36405063 41598634)) (.spT (.lf 34125303 34125303) (.lf 36369529 41545333)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_39_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34082165 34082165) (.lf 36352021 41510152)) (.spT (.lf 34040309 34040309) (.lf 36316538 41456928))) (.spC (.spT (.lf 33999699 33999699) (.lf 36281107 41421506)) (.spT (.lf 33960298 33960298) (.lf 36263392 41386076)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_39_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33922071 33922071) (.lf 36245668 41332912)) (.spT (.lf 33884985 33884985) (.lf 36210289 41297533))) (.spC (.spT (.lf 33849008 33849008) (.lf 36192600 41262163)) (.spT (.lf 33814108 33814108) (.lf 36174936 41226836)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_39_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33780255 33780255) (.lf 36157357 41191748)) (.spT (.lf 33747420 33747420) (.lf 36122065 41156456))) (.spC (.spT (.lf 33715577 33715577) (.lf 36104436 41121189)) (.spT (.lf 33684696 33684696) (.lf 36104436 41103560)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_39_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33654753 33654753) (.lf 36086807 41068301)) (.spT (.lf 33625723 33625723) (.lf 36069195 41033077))) (.spC (.spT (.lf 33597581 33597581) (.lf 36051583 41015474)) (.spT (.lf 33570304 33570304) (.lf 36033988 40980285)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_39_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33543869 33543869) (.lf 36016359 40962544)) (.spT (.lf 33518255 33518255) (.lf 35998773 40927372))) (.spC (.spT (.lf 33493440 33493440) (.lf 35998773 40909794)) (.spT (.lf 33469404 33469404) (.lf 35981204 40892225)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_39_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33446127 33446127) (.lf 35963626 40857070)) (.spT (.lf 33423590 33423590) (.lf 35963626 40839510))) (.spC (.spT (.lf 33401775 33401775) (.lf 35946074 40821966)) (.spT (.lf 33380664 33380664) (.lf 35946074 40804415)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_39 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34466699 34466699) (.lf 36601111 41901625)) (.spT (.lf 34413389 34413389) (.lf 36565386 41848036))) (.spC (.spT (.lf 34361671 34361671) (.lf 36529695 41794500)) (.spT (.lf 34311497 34311497) (.lf 36494038 41741016)))) (.spC (.spC (.spT (.lf 34262818 34262818) (.lf 36458417 41687549)) (.spT (.lf 34215589 34215589) (.lf 36422830 41634169))) (.spC (.spT (.lf 34169765 34169765) (.lf 36405063 41598634)) (.spT (.lf 34125303 34125303) (.lf 36369529 41545333))))) (.spC (.spC (.spC (.spT (.lf 34082165 34082165) (.lf 36352021 41510152)) (.spT (.lf 34040309 34040309) (.lf 36316538 41456928))) (.spC (.spT (.lf 33999699 33999699) (.lf 36281107 41421506)) (.spT (.lf 33960298 33960298) (.lf 36263392 41386076)))) (.spC (.spC (.spT (.lf 33922071 33922071) (.lf 36245668 41332912)) (.spT (.lf 33884985 33884985) (.lf 36210289 41297533))) (.spC (.spT (.lf 33849008 33849008) (.lf 36192600 41262163)) (.spT (.lf 33814108 33814108) (.lf 36174936 41226836)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33780255 33780255) (.lf 36157357 41191748)) (.spT (.lf 33747420 33747420) (.lf 36122065 41156456))) (.spC (.spT (.lf 33715577 33715577) (.lf 36104436 41121189)) (.spT (.lf 33684696 33684696) (.lf 36104436 41103560)))) (.spC (.spC (.spT (.lf 33654753 33654753) (.lf 36086807 41068301)) (.spT (.lf 33625723 33625723) (.lf 36069195 41033077))) (.spC (.spT (.lf 33597581 33597581) (.lf 36051583 41015474)) (.spT (.lf 33570304 33570304) (.lf 36033988 40980285))))) (.spC (.spC (.spC (.spT (.lf 33543869 33543869) (.lf 36016359 40962544)) (.spT (.lf 33518255 33518255) (.lf 35998773 40927372))) (.spC (.spT (.lf 33493440 33493440) (.lf 35998773 40909794)) (.spT (.lf 33469404 33469404) (.lf 35981204 40892225)))) (.spC (.spC (.spT (.lf 33446127 33446127) (.lf 35963626 40857070)) (.spT (.lf 33423590 33423590) (.lf 35963626 40839510))) (.spC (.spT (.lf 33401775 33401775) (.lf 35946074 40821966)) (.spT (.lf 33380664 33380664) (.lf 35946074 40804415))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B2a_sub_39_p0 c4_B2a_sub_39_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B2a_sub_39_p2 c4_B2a_sub_39_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B2a_sub_39_p4 c4_B2a_sub_39_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B2a_sub_39_p6 c4_B2a_sub_39_p7)))

private theorem c4_B2a_sub_40_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60456756 60456756) (.lf 64257267 74917799)) (.spT (.lf 60249879 60249879) (.lf 64194577 74729729))) (.spC (.spT (.lf 60062308 60062308) (.lf 64069197 74510406)) (.spT (.lf 59892309 59892309) (.lf 63944183 74322886)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_40_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59738344 59738344) (.lf 63882224 74167501)) (.spT (.lf 59599045 59599045) (.lf 63788738 74042853))) (.spC (.spT (.lf 59473190 59473190) (.lf 63695373 73887164)) (.spT (.lf 59359684 59359684) (.lf 63664272 73793860)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_40_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59257545 59257545) (.lf 63633792 73670712)) (.spT (.lf 59165889 59165889) (.lf 63602736 73577544))) (.spC (.spT (.lf 59083917 59083917) (.lf 63571695 73515493)) (.spT (.lf 59010907 59010907) (.lf 63540654 73422370)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_40_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58946204 58946204) (.lf 63540654 73360258)) (.spT (.lf 58889212 58889212) (.lf 63540654 73329232))) (.spC (.spT (.lf 58839389 58839389) (.lf 63540654 73267181)) (.spT (.lf 58796241 58796241) (.lf 63540654 73236155)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_40_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58759315 58759315) (.lf 63571105 73205704)) (.spT (.lf 58728197 58728197) (.lf 63571105 73174664))) (.spC (.spT (.lf 58702507 58702507) (.lf 63602161 73143608)) (.spT (.lf 58681896 58681896) (.lf 63633216 73143608)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_40_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58666041 58666041) (.lf 63664272 73143608)) (.spT (.lf 58654647 58654647) (.lf 63695358 73143608))) (.spC (.spT (.lf 58647440 58647440) (.lf 63726444 73112491)) (.spT (.lf 58644167 58644167) (.lf 63757576 73143623)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_40_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58644594 58644594) (.lf 63819718 73143410)) (.spT (.lf 58648504 58648504) (.lf 63850880 73143410))) (.spC (.spT (.lf 58655694 58655694) (.lf 63913204 73174587)) (.spT (.lf 58665979 58665979) (.lf 63944427 73174587)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_40_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58679183 58679183) (.lf 64006934 73205795)) (.spT (.lf 58695145 58695145) (.lf 64069471 73237064))) (.spC (.spT (.lf 58713714 58713714) (.lf 64100785 73268363)) (.spT (.lf 58734747 58734747) (.lf 64163414 73299677)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_40 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 60456756 60456756) (.lf 64257267 74917799)) (.spT (.lf 60249879 60249879) (.lf 64194577 74729729))) (.spC (.spT (.lf 60062308 60062308) (.lf 64069197 74510406)) (.spT (.lf 59892309 59892309) (.lf 63944183 74322886)))) (.spC (.spC (.spT (.lf 59738344 59738344) (.lf 63882224 74167501)) (.spT (.lf 59599045 59599045) (.lf 63788738 74042853))) (.spC (.spT (.lf 59473190 59473190) (.lf 63695373 73887164)) (.spT (.lf 59359684 59359684) (.lf 63664272 73793860))))) (.spC (.spC (.spC (.spT (.lf 59257545 59257545) (.lf 63633792 73670712)) (.spT (.lf 59165889 59165889) (.lf 63602736 73577544))) (.spC (.spT (.lf 59083917 59083917) (.lf 63571695 73515493)) (.spT (.lf 59010907 59010907) (.lf 63540654 73422370)))) (.spC (.spC (.spT (.lf 58946204 58946204) (.lf 63540654 73360258)) (.spT (.lf 58889212 58889212) (.lf 63540654 73329232))) (.spC (.spT (.lf 58839389 58839389) (.lf 63540654 73267181)) (.spT (.lf 58796241 58796241) (.lf 63540654 73236155)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58759315 58759315) (.lf 63571105 73205704)) (.spT (.lf 58728197 58728197) (.lf 63571105 73174664))) (.spC (.spT (.lf 58702507 58702507) (.lf 63602161 73143608)) (.spT (.lf 58681896 58681896) (.lf 63633216 73143608)))) (.spC (.spC (.spT (.lf 58666041 58666041) (.lf 63664272 73143608)) (.spT (.lf 58654647 58654647) (.lf 63695358 73143608))) (.spC (.spT (.lf 58647440 58647440) (.lf 63726444 73112491)) (.spT (.lf 58644167 58644167) (.lf 63757576 73143623))))) (.spC (.spC (.spC (.spT (.lf 58644594 58644594) (.lf 63819718 73143410)) (.spT (.lf 58648504 58648504) (.lf 63850880 73143410))) (.spC (.spT (.lf 58655694 58655694) (.lf 63913204 73174587)) (.spT (.lf 58665979 58665979) (.lf 63944427 73174587)))) (.spC (.spC (.spT (.lf 58679183 58679183) (.lf 64006934 73205795)) (.spT (.lf 58695145 58695145) (.lf 64069471 73237064))) (.spC (.spT (.lf 58713714 58713714) (.lf 64100785 73268363)) (.spT (.lf 58734747 58734747) (.lf 64163414 73299677))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B2a_sub_40_p0 c4_B2a_sub_40_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B2a_sub_40_p2 c4_B2a_sub_40_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B2a_sub_40_p4 c4_B2a_sub_40_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B2a_sub_40_p6 c4_B2a_sub_40_p7)))

private theorem c4_B2a_sub_41_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97684856 115174548) (.lf 114712492 135338853)) (.spT (.lf 97828019 114640205) (.lf 114880610 135282814))) (.spC (.spT (.lf 98019277 114655887) (.lf 115105206 135338853)) (.spT (.lf 98306723 114707750) (.lf 115442758 135451371)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_41_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 98320339 114826073) (.lf 115724169 135620260)) (.spT (.lf 98560731 114944998) (.lf 116007113 135790027))) (.spC (.spT (.lf 98670775 115100661) (.lf 116404232 136017047)) (.spT (.lf 98960274 115266979) (.lf 116745761 136244733)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_41_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99296053 115476323) (.lf 117141888 136525256)) (.spT (.lf 99587529 115701087) (.lf 117485748 136811807))) (.spC (.spT (.lf 99977091 115905647) (.lf 117945324 137098947)) (.spT (.lf 100319311 115716851) (.lf 118349049 137444997)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_41_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100662961 116396165) (.lf 118754460 137734857)) (.spT (.lf 101007697 116206208) (.lf 119161154 138083451))) (.spC (.spT (.lf 100935400 116469933) (.lf 119627141 138432728)) (.spT (.lf 101280900 116745739) (.lf 120036623 138783712)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_41 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 97684856 115174548) (.lf 114712492 135338853)) (.spT (.lf 97828019 114640205) (.lf 114880610 135282814))) (.spC (.spT (.lf 98019277 114655887) (.lf 115105206 135338853)) (.spT (.lf 98306723 114707750) (.lf 115442758 135451371)))) (.spC (.spC (.spT (.lf 98320339 114826073) (.lf 115724169 135620260)) (.spT (.lf 98560731 114944998) (.lf 116007113 135790027))) (.spC (.spT (.lf 98670775 115100661) (.lf 116404232 136017047)) (.spT (.lf 98960274 115266979) (.lf 116745761 136244733))))) (.spC (.spC (.spC (.spT (.lf 99296053 115476323) (.lf 117141888 136525256)) (.spT (.lf 99587529 115701087) (.lf 117485748 136811807))) (.spC (.spT (.lf 99977091 115905647) (.lf 117945324 137098947)) (.spT (.lf 100319311 115716851) (.lf 118349049 137444997)))) (.spC (.spC (.spT (.lf 100662961 116396165) (.lf 118754460 137734857)) (.spT (.lf 101007697 116206208) (.lf 119161154 138083451))) (.spC (.spT (.lf 100935400 116469933) (.lf 119627141 138432728)) (.spT (.lf 101280900 116745739) (.lf 120036623 138783712)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B2a_sub_41_p0 c4_B2a_sub_41_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B2a_sub_41_p2 c4_B2a_sub_41_p3))

private theorem c4_B2a_sub_42_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 181665599 217206145) (.lf 181665599 217206145)) (.lf 214315177 259064578)) (.spT (.spC (.lf 182780455 218436841) (.lf 182780455 218436841)) (.lf 216628687 260747131))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_42_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 184395066 219762234) (.lf 184395066 219762234)) (.lf 218542301 262446277)) (.spT (.spC (.lf 186385592 221017204) (.lf 186385592 221017204)) (.lf 220901442 264162017))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_42_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 188032750 222581635) (.lf 188032750 222581635)) (.lf 222853630 266107734)) (.spT (.spC (.lf 189438485 223904076) (.lf 189438485 223904076)) (.lf 225040614 267857321))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_42_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 191206404 225482445) (.lf 191206404 225482445)) (.lf 227140787 269845880)) (.spT (.spC (.lf 192727467 226807909) (.lf 192727467 226807909)) (.lf 229480147 271628250))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_42 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 181665599 217206145) (.lf 181665599 217206145)) (.lf 214315177 259064578)) (.spT (.spC (.lf 182780455 218436841) (.lf 182780455 218436841)) (.lf 216628687 260747131))) (.spC (.spT (.spC (.lf 184395066 219762234) (.lf 184395066 219762234)) (.lf 218542301 262446277)) (.spT (.spC (.lf 186385592 221017204) (.lf 186385592 221017204)) (.lf 220901442 264162017)))) (.spC (.spC (.spT (.spC (.lf 188032750 222581635) (.lf 188032750 222581635)) (.lf 222853630 266107734)) (.spT (.spC (.lf 189438485 223904076) (.lf 189438485 223904076)) (.lf 225040614 267857321))) (.spC (.spT (.spC (.lf 191206404 225482445) (.lf 191206404 225482445)) (.lf 227140787 269845880)) (.spT (.spC (.lf 192727467 226807909) (.lf 192727467 226807909)) (.lf 229480147 271628250))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B2a_sub_42_p0 c4_B2a_sub_42_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B2a_sub_42_p2 c4_B2a_sub_42_p3))

private theorem c4_B2a_sub_43_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 345543419 431362836) (.lf 345543419 431362836)) (.spC (.lf 471922726 608933760) (.lf 471922726 608933760))) (.spT (.spC (.lf 354079571 438092169) (.lf 354079571 438092169)) (.lf 484400524 620049726))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_43_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 362152722 445180583) (.lf 362152722 445180583)) (.lf 494606727 629610210)) (.spT (.spC (.lf 370010079 452502211) (.lf 370010079 452502211)) (.lf 506194344 640076765))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_43 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 345543419 431362836) (.lf 345543419 431362836)) (.spC (.lf 471922726 608933760) (.lf 471922726 608933760))) (.spT (.spC (.lf 354079571 438092169) (.lf 354079571 438092169)) (.lf 484400524 620049726))) (.spC (.spT (.spC (.lf 362152722 445180583) (.lf 362152722 445180583)) (.lf 494606727 629610210)) (.spT (.spC (.lf 370010079 452502211) (.lf 370010079 452502211)) (.lf 506194344 640076765)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B2a_sub_43_p0 c4_B2a_sub_43_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34466699 34466699) (.lf 36601111 41901625)) (.spT (.lf 34413389 34413389) (.lf 36565386 41848036))) (.spC (.spT (.lf 34361671 34361671) (.lf 36529695 41794500)) (.spT (.lf 34311497 34311497) (.lf 36494038 41741016)))) (.spC (.spC (.spT (.lf 34262818 34262818) (.lf 36458417 41687549)) (.spT (.lf 34215589 34215589) (.lf 36422830 41634169))) (.spC (.spT (.lf 34169765 34169765) (.lf 36405063 41598634)) (.spT (.lf 34125303 34125303) (.lf 36369529 41545333))))) (.spC (.spC (.spC (.spT (.lf 34082165 34082165) (.lf 36352021 41510152)) (.spT (.lf 34040309 34040309) (.lf 36316538 41456928))) (.spC (.spT (.lf 33999699 33999699) (.lf 36281107 41421506)) (.spT (.lf 33960298 33960298) (.lf 36263392 41386076)))) (.spC (.spC (.spT (.lf 33922071 33922071) (.lf 36245668 41332912)) (.spT (.lf 33884985 33884985) (.lf 36210289 41297533))) (.spC (.spT (.lf 33849008 33849008) (.lf 36192600 41262163)) (.spT (.lf 33814108 33814108) (.lf 36174936 41226836)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33780255 33780255) (.lf 36157357 41191748)) (.spT (.lf 33747420 33747420) (.lf 36122065 41156456))) (.spC (.spT (.lf 33715577 33715577) (.lf 36104436 41121189)) (.spT (.lf 33684696 33684696) (.lf 36104436 41103560)))) (.spC (.spC (.spT (.lf 33654753 33654753) (.lf 36086807 41068301)) (.spT (.lf 33625723 33625723) (.lf 36069195 41033077))) (.spC (.spT (.lf 33597581 33597581) (.lf 36051583 41015474)) (.spT (.lf 33570304 33570304) (.lf 36033988 40980285))))) (.spC (.spC (.spC (.spT (.lf 33543869 33543869) (.lf 36016359 40962544)) (.spT (.lf 33518255 33518255) (.lf 35998773 40927372))) (.spC (.spT (.lf 33493440 33493440) (.lf 35998773 40909794)) (.spT (.lf 33469404 33469404) (.lf 35981204 40892225)))) (.spC (.spC (.spT (.lf 33446127 33446127) (.lf 35963626 40857070)) (.spT (.lf 33423590 33423590) (.lf 35963626 40839510))) (.spC (.spT (.lf 33401775 33401775) (.lf 35946074 40821966)) (.spT (.lf 33380664 33380664) (.lf 35946074 40804415))))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 60456756 60456756) (.lf 64257267 74917799)) (.spT (.lf 60249879 60249879) (.lf 64194577 74729729))) (.spC (.spT (.lf 60062308 60062308) (.lf 64069197 74510406)) (.spT (.lf 59892309 59892309) (.lf 63944183 74322886)))) (.spC (.spC (.spT (.lf 59738344 59738344) (.lf 63882224 74167501)) (.spT (.lf 59599045 59599045) (.lf 63788738 74042853))) (.spC (.spT (.lf 59473190 59473190) (.lf 63695373 73887164)) (.spT (.lf 59359684 59359684) (.lf 63664272 73793860))))) (.spC (.spC (.spC (.spT (.lf 59257545 59257545) (.lf 63633792 73670712)) (.spT (.lf 59165889 59165889) (.lf 63602736 73577544))) (.spC (.spT (.lf 59083917 59083917) (.lf 63571695 73515493)) (.spT (.lf 59010907 59010907) (.lf 63540654 73422370)))) (.spC (.spC (.spT (.lf 58946204 58946204) (.lf 63540654 73360258)) (.spT (.lf 58889212 58889212) (.lf 63540654 73329232))) (.spC (.spT (.lf 58839389 58839389) (.lf 63540654 73267181)) (.spT (.lf 58796241 58796241) (.lf 63540654 73236155)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58759315 58759315) (.lf 63571105 73205704)) (.spT (.lf 58728197 58728197) (.lf 63571105 73174664))) (.spC (.spT (.lf 58702507 58702507) (.lf 63602161 73143608)) (.spT (.lf 58681896 58681896) (.lf 63633216 73143608)))) (.spC (.spC (.spT (.lf 58666041 58666041) (.lf 63664272 73143608)) (.spT (.lf 58654647 58654647) (.lf 63695358 73143608))) (.spC (.spT (.lf 58647440 58647440) (.lf 63726444 73112491)) (.spT (.lf 58644167 58644167) (.lf 63757576 73143623))))) (.spC (.spC (.spC (.spT (.lf 58644594 58644594) (.lf 63819718 73143410)) (.spT (.lf 58648504 58648504) (.lf 63850880 73143410))) (.spC (.spT (.lf 58655694 58655694) (.lf 63913204 73174587)) (.spT (.lf 58665979 58665979) (.lf 63944427 73174587)))) (.spC (.spC (.spT (.lf 58679183 58679183) (.lf 64006934 73205795)) (.spT (.lf 58695145 58695145) (.lf 64069471 73237064))) (.spC (.spT (.lf 58713714 58713714) (.lf 64100785 73268363)) (.spT (.lf 58734747 58734747) (.lf 64163414 73299677))))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 97684856 115174548) (.lf 114712492 135338853)) (.spT (.lf 97828019 114640205) (.lf 114880610 135282814))) (.spC (.spT (.lf 98019277 114655887) (.lf 115105206 135338853)) (.spT (.lf 98306723 114707750) (.lf 115442758 135451371)))) (.spC (.spC (.spT (.lf 98320339 114826073) (.lf 115724169 135620260)) (.spT (.lf 98560731 114944998) (.lf 116007113 135790027))) (.spC (.spT (.lf 98670775 115100661) (.lf 116404232 136017047)) (.spT (.lf 98960274 115266979) (.lf 116745761 136244733))))) (.spC (.spC (.spC (.spT (.lf 99296053 115476323) (.lf 117141888 136525256)) (.spT (.lf 99587529 115701087) (.lf 117485748 136811807))) (.spC (.spT (.lf 99977091 115905647) (.lf 117945324 137098947)) (.spT (.lf 100319311 115716851) (.lf 118349049 137444997)))) (.spC (.spC (.spT (.lf 100662961 116396165) (.lf 118754460 137734857)) (.spT (.lf 101007697 116206208) (.lf 119161154 138083451))) (.spC (.spT (.lf 100935400 116469933) (.lf 119627141 138432728)) (.spT (.lf 101280900 116745739) (.lf 120036623 138783712)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 181665599 217206145) (.lf 181665599 217206145)) (.lf 214315177 259064578)) (.spT (.spC (.lf 182780455 218436841) (.lf 182780455 218436841)) (.lf 216628687 260747131))) (.spC (.spT (.spC (.lf 184395066 219762234) (.lf 184395066 219762234)) (.lf 218542301 262446277)) (.spT (.spC (.lf 186385592 221017204) (.lf 186385592 221017204)) (.lf 220901442 264162017)))) (.spC (.spC (.spT (.spC (.lf 188032750 222581635) (.lf 188032750 222581635)) (.lf 222853630 266107734)) (.spT (.spC (.lf 189438485 223904076) (.lf 189438485 223904076)) (.lf 225040614 267857321))) (.spC (.spT (.spC (.lf 191206404 225482445) (.lf 191206404 225482445)) (.lf 227140787 269845880)) (.spT (.spC (.lf 192727467 226807909) (.lf 192727467 226807909)) (.lf 229480147 271628250))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 345543419 431362836) (.lf 345543419 431362836)) (.spC (.lf 471922726 608933760) (.lf 471922726 608933760))) (.spT (.spC (.lf 354079571 438092169) (.lf 354079571 438092169)) (.lf 484400524 620049726))) (.spC (.spT (.spC (.lf 362152722 445180583) (.lf 362152722 445180583)) (.lf 494606727 629610210)) (.spT (.spC (.lf 370010079 452502211) (.lf 370010079 452502211)) (.lf 506194344 640076765)))) = true) :=
  ⟨c4_B2a_sub_39, c4_B2a_sub_40, c4_B2a_sub_41, c4_B2a_sub_42, c4_B2a_sub_43⟩

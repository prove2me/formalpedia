-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:59.914845+00:00
-- url     : https://prove2.me/submissions/118d3659-ddff-43dd-bf5d-09911efbfdc1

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_49_p0 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11031112 16802491) (.lf 13258050 20168792)) (.spT (.lf 10998889 16747777) (.lf 13219322 20104245))) (.lf 17625762 26834394)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p1 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11023585 16695067) (.lf 13187092 20043352)) (.spT (.lf 11002075 16630840) (.lf 13161361 19972592))) (.lf 17565635 26679783)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p2 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10924001 16577410) (.lf 13129316 19911025)) (.spT (.lf 10902676 16526248) (.lf 13103686 19853356))) (.lf 17497211 26534420)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p3 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10876092 16471753) (.lf 13071735 19790748)) (.spT (.lf 10849526 16416002) (.lf 13039806 19726890))) (.lf 17437494 26397923)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p4 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10829886 16358069) (.lf 13016201 19662964)) (.spT (.lf 10803536 16309105) (.lf 12984531 19605958))) (.lf 17386372 26261679)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p5 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10782415 16256406) (.lf 12959146 19546814)) (.spT (.lf 10761417 16199721) (.lf 12933909 19483722))) (.lf 17318589 26126113)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p6 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10684759 16103571) (.lf 12902351 19429959)) (.spT (.lf 10658724 16048800) (.lf 12870912 19367082))) (.lf 17259493 25999382)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p7 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10639026 15998078) (.lf 12847126 19310227)) (.spT (.lf 10618368 15954617) (.lf 12822180 19260336))) (.lf 17208977 25873093)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p8 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10597419 15903197) (.lf 12796883 19202394)) (.spT (.lf 10576822 15847428) (.lf 12772011 19140212))) (.lf 17158336 25745946)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p9 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10550987 15802104) (.lf 12740814 19086845)) (.spT (.lf 10530460 15758919) (.lf 12716027 19037270))) (.lf 17099775 25620459)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p10 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10509902 15708902) (.lf 12691203 18980853)) (.spT (.lf 10489435 15659665) (.lf 12666488 18925244))) (.lf 17049775 25495362)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p11 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10468938 15611963) (.lf 12641736 18871161)) (.spT (.lf 10448531 15562870) (.lf 12617094 18815715))) (.lf 16999873 25378925)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p12 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10428152 15521397) (.lf 12592485 18767897)) (.spT (.lf 10358711 15423354) (.lf 12567915 18712613))) (.lf 16950164 25262775)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p13 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10338496 15381154) (.lf 12543389 18663994)) (.spT (.lf 10323345 15330816) (.lf 12525006 18608845))) (.lf 16908823 25155286)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p14 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10303251 15289842) (.lf 12500626 18561490)) (.spT (.lf 10283107 15247359) (.lf 12476187 18512612))) (.lf 16859414 25039923)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_49_p15 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10258014 15200859) (.lf 12445743 18458143)) (.spT (.lf 10247967 15167480) (.lf 12433553 18421574))) (.lf 16818273 24932958)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_49 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11031112 16802491) (.lf 13258050 20168792)) (.spT (.lf 10998889 16747777) (.lf 13219322 20104245))) (.lf 17625762 26834394)) (.spT (.spC (.spT (.lf 11023585 16695067) (.lf 13187092 20043352)) (.spT (.lf 11002075 16630840) (.lf 13161361 19972592))) (.lf 17565635 26679783))) (.spC (.spT (.spC (.spT (.lf 10924001 16577410) (.lf 13129316 19911025)) (.spT (.lf 10902676 16526248) (.lf 13103686 19853356))) (.lf 17497211 26534420)) (.spT (.spC (.spT (.lf 10876092 16471753) (.lf 13071735 19790748)) (.spT (.lf 10849526 16416002) (.lf 13039806 19726890))) (.lf 17437494 26397923)))) (.spC (.spC (.spT (.spC (.spT (.lf 10829886 16358069) (.lf 13016201 19662964)) (.spT (.lf 10803536 16309105) (.lf 12984531 19605958))) (.lf 17386372 26261679)) (.spT (.spC (.spT (.lf 10782415 16256406) (.lf 12959146 19546814)) (.spT (.lf 10761417 16199721) (.lf 12933909 19483722))) (.lf 17318589 26126113))) (.spC (.spT (.spC (.spT (.lf 10684759 16103571) (.lf 12902351 19429959)) (.spT (.lf 10658724 16048800) (.lf 12870912 19367082))) (.lf 17259493 25999382)) (.spT (.spC (.spT (.lf 10639026 15998078) (.lf 12847126 19310227)) (.spT (.lf 10618368 15954617) (.lf 12822180 19260336))) (.lf 17208977 25873093))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10597419 15903197) (.lf 12796883 19202394)) (.spT (.lf 10576822 15847428) (.lf 12772011 19140212))) (.lf 17158336 25745946)) (.spT (.spC (.spT (.lf 10550987 15802104) (.lf 12740814 19086845)) (.spT (.lf 10530460 15758919) (.lf 12716027 19037270))) (.lf 17099775 25620459))) (.spC (.spT (.spC (.spT (.lf 10509902 15708902) (.lf 12691203 18980853)) (.spT (.lf 10489435 15659665) (.lf 12666488 18925244))) (.lf 17049775 25495362)) (.spT (.spC (.spT (.lf 10468938 15611963) (.lf 12641736 18871161)) (.spT (.lf 10448531 15562870) (.lf 12617094 18815715))) (.lf 16999873 25378925)))) (.spC (.spC (.spT (.spC (.spT (.lf 10428152 15521397) (.lf 12592485 18767897)) (.spT (.lf 10358711 15423354) (.lf 12567915 18712613))) (.lf 16950164 25262775)) (.spT (.spC (.spT (.lf 10338496 15381154) (.lf 12543389 18663994)) (.spT (.lf 10323345 15330816) (.lf 12525006 18608845))) (.lf 16908823 25155286))) (.spC (.spT (.spC (.spT (.lf 10303251 15289842) (.lf 12500626 18561490)) (.spT (.lf 10283107 15247359) (.lf 12476187 18512612))) (.lf 16859414 25039923)) (.spT (.spC (.spT (.lf 10258014 15200859) (.lf 12445743 18458143)) (.spT (.lf 10247967 15167480) (.lf 12433553 18421574))) (.lf 16818273 24932958)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B8_sub_49_p0 c4_B8_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B8_sub_49_p2 c4_B8_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B8_sub_49_p4 c4_B8_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B8_sub_49_p6 c4_B8_sub_49_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B8_sub_49_p8 c4_B8_sub_49_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B8_sub_49_p10 c4_B8_sub_49_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B8_sub_49_p12 c4_B8_sub_49_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B8_sub_49_p14 c4_B8_sub_49_p15))))

private theorem c4_B8_sub_50_p0 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10229504 15116503) (.lf 12411152 18364735)) (.spT (.lf 10199447 15065268) (.lf 12374684 18303955))) (.lf 16771530 24821553)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p1 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10137387 14986048) (.lf 12357958 18268630)) (.spT (.lf 10175723 14989250) (.lf 12345901 18220404))) (.lf 16722490 24723474)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p2 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10107697 14902164) (.lf 12321764 18175133)) (.spT (.lf 10087956 14860425) (.lf 12297698 18127001))) (.lf 16689797 24617357)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p3 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10073768 14826190) (.lf 12280403 18088172)) (.spT (.lf 10044399 14776028) (.lf 12244600 18028500))) (.lf 20996257 30947008)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p4 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10034637 14742202) (.lf 12232701 17991513)) (.spT (.lf 10015096 14700885) (.lf 12208878 17943868))) (.lf 20955428 30837255)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p5 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10005268 14667983) (.lf 12196898 17907784)) (.spT (.lf 9985783 14626787) (.lf 12173145 17860279))) (.lf 20958783 30785923)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p6 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9975965 14628539) (.lf 12161176 17811347)) (.spT (.lf 9956518 14551773) (.lf 12137470 17775788))) (.lf 20917767 30676137)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p7 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9941957 14513152) (.lf 12119719 17732452)) (.spT (.lf 9922558 14478049) (.lf 12096071 17691068))) (.lf 20866798 30571807)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p8 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9907614 14444629) (.lf 12077853 17652809)) (.spT (.lf 9845990 14402149) (.lf 12060161 17605630))) (.lf 20815023 30466204)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p9 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9831584 14370210) (.lf 12042514 17569003)) (.spT (.lf 9812363 14329377) (.lf 12018971 17521916))) (.lf 20774408 30357397)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p10 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9798013 14295850) (.lf 12001394 17483721)) (.spT (.lf 9783625 14259411) (.lf 11983770 17442600))) (.lf 20733873 30264784)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p11 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9774108 14226047) (.lf 11972113 17406139)) (.spT (.lf 9745389 14188487) (.lf 11936936 17359236))) (.lf 20693416 30156401)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p12 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9745519 14156868) (.lf 11937095 17327659)) (.spT (.lf 9726410 14081438) (.lf 11913689 17292550))) (.lf 20653116 30064793)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p13 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9707432 14043946) (.lf 11890443 17248791)) (.spT (.lf 9697896 14012053) (.lf 11878762 17213751))) (.lf 20612818 29972753)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p14 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9679103 13976806) (.lf 11855743 17172299)) (.spT (.lf 9623329 13945007) (.lf 11844097 17137361))) (.lf 20552663 29859128)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_50_p15 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9604551 13907713) (.lf 11820986 17093838)) (.spT (.lf 9595107 13875975) (.lf 11809363 17058968))) (.lf 20512561 29767536)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_50 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10229504 15116503) (.lf 12411152 18364735)) (.spT (.lf 10199447 15065268) (.lf 12374684 18303955))) (.lf 16771530 24821553)) (.spT (.spC (.spT (.lf 10137387 14986048) (.lf 12357958 18268630)) (.spT (.lf 10175723 14989250) (.lf 12345901 18220404))) (.lf 16722490 24723474))) (.spC (.spT (.spC (.spT (.lf 10107697 14902164) (.lf 12321764 18175133)) (.spT (.lf 10087956 14860425) (.lf 12297698 18127001))) (.lf 16689797 24617357)) (.spT (.spC (.spT (.lf 10073768 14826190) (.lf 12280403 18088172)) (.spT (.lf 10044399 14776028) (.lf 12244600 18028500))) (.lf 20996257 30947008)))) (.spC (.spC (.spT (.spC (.spT (.lf 10034637 14742202) (.lf 12232701 17991513)) (.spT (.lf 10015096 14700885) (.lf 12208878 17943868))) (.lf 20955428 30837255)) (.spT (.spC (.spT (.lf 10005268 14667983) (.lf 12196898 17907784)) (.spT (.lf 9985783 14626787) (.lf 12173145 17860279))) (.lf 20958783 30785923))) (.spC (.spT (.spC (.spT (.lf 9975965 14628539) (.lf 12161176 17811347)) (.spT (.lf 9956518 14551773) (.lf 12137470 17775788))) (.lf 20917767 30676137)) (.spT (.spC (.spT (.lf 9941957 14513152) (.lf 12119719 17732452)) (.spT (.lf 9922558 14478049) (.lf 12096071 17691068))) (.lf 20866798 30571807))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9907614 14444629) (.lf 12077853 17652809)) (.spT (.lf 9845990 14402149) (.lf 12060161 17605630))) (.lf 20815023 30466204)) (.spT (.spC (.spT (.lf 9831584 14370210) (.lf 12042514 17569003)) (.spT (.lf 9812363 14329377) (.lf 12018971 17521916))) (.lf 20774408 30357397))) (.spC (.spT (.spC (.spT (.lf 9798013 14295850) (.lf 12001394 17483721)) (.spT (.lf 9783625 14259411) (.lf 11983770 17442600))) (.lf 20733873 30264784)) (.spT (.spC (.spT (.lf 9774108 14226047) (.lf 11972113 17406139)) (.spT (.lf 9745389 14188487) (.lf 11936936 17359236))) (.lf 20693416 30156401)))) (.spC (.spC (.spT (.spC (.spT (.lf 9745519 14156868) (.lf 11937095 17327659)) (.spT (.lf 9726410 14081438) (.lf 11913689 17292550))) (.lf 20653116 30064793)) (.spT (.spC (.spT (.lf 9707432 14043946) (.lf 11890443 17248791)) (.spT (.lf 9697896 14012053) (.lf 11878762 17213751))) (.lf 20612818 29972753))) (.spC (.spT (.spC (.spT (.lf 9679103 13976806) (.lf 11855743 17172299)) (.spT (.lf 9623329 13945007) (.lf 11844097 17137361))) (.lf 20552663 29859128)) (.spT (.spC (.spT (.lf 9604551 13907713) (.lf 11820986 17093838)) (.spT (.lf 9595107 13875975) (.lf 11809363 17058968))) (.lf 20512561 29767536)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B8_sub_50_p0 c4_B8_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B8_sub_50_p2 c4_B8_sub_50_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B8_sub_50_p4 c4_B8_sub_50_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B8_sub_50_p6 c4_B8_sub_50_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B8_sub_50_p8 c4_B8_sub_50_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B8_sub_50_p10 c4_B8_sub_50_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B8_sub_50_p12 c4_B8_sub_50_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B8_sub_50_p14 c4_B8_sub_50_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11031112 16802491) (.lf 13258050 20168792)) (.spT (.lf 10998889 16747777) (.lf 13219322 20104245))) (.lf 17625762 26834394)) (.spT (.spC (.spT (.lf 11023585 16695067) (.lf 13187092 20043352)) (.spT (.lf 11002075 16630840) (.lf 13161361 19972592))) (.lf 17565635 26679783))) (.spC (.spT (.spC (.spT (.lf 10924001 16577410) (.lf 13129316 19911025)) (.spT (.lf 10902676 16526248) (.lf 13103686 19853356))) (.lf 17497211 26534420)) (.spT (.spC (.spT (.lf 10876092 16471753) (.lf 13071735 19790748)) (.spT (.lf 10849526 16416002) (.lf 13039806 19726890))) (.lf 17437494 26397923)))) (.spC (.spC (.spT (.spC (.spT (.lf 10829886 16358069) (.lf 13016201 19662964)) (.spT (.lf 10803536 16309105) (.lf 12984531 19605958))) (.lf 17386372 26261679)) (.spT (.spC (.spT (.lf 10782415 16256406) (.lf 12959146 19546814)) (.spT (.lf 10761417 16199721) (.lf 12933909 19483722))) (.lf 17318589 26126113))) (.spC (.spT (.spC (.spT (.lf 10684759 16103571) (.lf 12902351 19429959)) (.spT (.lf 10658724 16048800) (.lf 12870912 19367082))) (.lf 17259493 25999382)) (.spT (.spC (.spT (.lf 10639026 15998078) (.lf 12847126 19310227)) (.spT (.lf 10618368 15954617) (.lf 12822180 19260336))) (.lf 17208977 25873093))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10597419 15903197) (.lf 12796883 19202394)) (.spT (.lf 10576822 15847428) (.lf 12772011 19140212))) (.lf 17158336 25745946)) (.spT (.spC (.spT (.lf 10550987 15802104) (.lf 12740814 19086845)) (.spT (.lf 10530460 15758919) (.lf 12716027 19037270))) (.lf 17099775 25620459))) (.spC (.spT (.spC (.spT (.lf 10509902 15708902) (.lf 12691203 18980853)) (.spT (.lf 10489435 15659665) (.lf 12666488 18925244))) (.lf 17049775 25495362)) (.spT (.spC (.spT (.lf 10468938 15611963) (.lf 12641736 18871161)) (.spT (.lf 10448531 15562870) (.lf 12617094 18815715))) (.lf 16999873 25378925)))) (.spC (.spC (.spT (.spC (.spT (.lf 10428152 15521397) (.lf 12592485 18767897)) (.spT (.lf 10358711 15423354) (.lf 12567915 18712613))) (.lf 16950164 25262775)) (.spT (.spC (.spT (.lf 10338496 15381154) (.lf 12543389 18663994)) (.spT (.lf 10323345 15330816) (.lf 12525006 18608845))) (.lf 16908823 25155286))) (.spC (.spT (.spC (.spT (.lf 10303251 15289842) (.lf 12500626 18561490)) (.spT (.lf 10283107 15247359) (.lf 12476187 18512612))) (.lf 16859414 25039923)) (.spT (.spC (.spT (.lf 10258014 15200859) (.lf 12445743 18458143)) (.spT (.lf 10247967 15167480) (.lf 12433553 18421574))) (.lf 16818273 24932958)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10229504 15116503) (.lf 12411152 18364735)) (.spT (.lf 10199447 15065268) (.lf 12374684 18303955))) (.lf 16771530 24821553)) (.spT (.spC (.spT (.lf 10137387 14986048) (.lf 12357958 18268630)) (.spT (.lf 10175723 14989250) (.lf 12345901 18220404))) (.lf 16722490 24723474))) (.spC (.spT (.spC (.spT (.lf 10107697 14902164) (.lf 12321764 18175133)) (.spT (.lf 10087956 14860425) (.lf 12297698 18127001))) (.lf 16689797 24617357)) (.spT (.spC (.spT (.lf 10073768 14826190) (.lf 12280403 18088172)) (.spT (.lf 10044399 14776028) (.lf 12244600 18028500))) (.lf 20996257 30947008)))) (.spC (.spC (.spT (.spC (.spT (.lf 10034637 14742202) (.lf 12232701 17991513)) (.spT (.lf 10015096 14700885) (.lf 12208878 17943868))) (.lf 20955428 30837255)) (.spT (.spC (.spT (.lf 10005268 14667983) (.lf 12196898 17907784)) (.spT (.lf 9985783 14626787) (.lf 12173145 17860279))) (.lf 20958783 30785923))) (.spC (.spT (.spC (.spT (.lf 9975965 14628539) (.lf 12161176 17811347)) (.spT (.lf 9956518 14551773) (.lf 12137470 17775788))) (.lf 20917767 30676137)) (.spT (.spC (.spT (.lf 9941957 14513152) (.lf 12119719 17732452)) (.spT (.lf 9922558 14478049) (.lf 12096071 17691068))) (.lf 20866798 30571807))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9907614 14444629) (.lf 12077853 17652809)) (.spT (.lf 9845990 14402149) (.lf 12060161 17605630))) (.lf 20815023 30466204)) (.spT (.spC (.spT (.lf 9831584 14370210) (.lf 12042514 17569003)) (.spT (.lf 9812363 14329377) (.lf 12018971 17521916))) (.lf 20774408 30357397))) (.spC (.spT (.spC (.spT (.lf 9798013 14295850) (.lf 12001394 17483721)) (.spT (.lf 9783625 14259411) (.lf 11983770 17442600))) (.lf 20733873 30264784)) (.spT (.spC (.spT (.lf 9774108 14226047) (.lf 11972113 17406139)) (.spT (.lf 9745389 14188487) (.lf 11936936 17359236))) (.lf 20693416 30156401)))) (.spC (.spC (.spT (.spC (.spT (.lf 9745519 14156868) (.lf 11937095 17327659)) (.spT (.lf 9726410 14081438) (.lf 11913689 17292550))) (.lf 20653116 30064793)) (.spT (.spC (.spT (.lf 9707432 14043946) (.lf 11890443 17248791)) (.spT (.lf 9697896 14012053) (.lf 11878762 17213751))) (.lf 20612818 29972753))) (.spC (.spT (.spC (.spT (.lf 9679103 13976806) (.lf 11855743 17172299)) (.spT (.lf 9623329 13945007) (.lf 11844097 17137361))) (.lf 20552663 29859128)) (.spT (.spC (.spT (.lf 9604551 13907713) (.lf 11820986 17093838)) (.spT (.lf 9595107 13875975) (.lf 11809363 17058968))) (.lf 20512561 29767536)))))) = true) :=
  ⟨c4_B8_sub_49, c4_B8_sub_50⟩

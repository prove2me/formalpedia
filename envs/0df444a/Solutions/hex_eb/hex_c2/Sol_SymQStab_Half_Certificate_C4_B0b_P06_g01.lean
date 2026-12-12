-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P06_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:54.832877+00:00
-- url     : https://prove2.me/submissions/092446f9-9b1f-46fe-8cf9-f223a49c1c6b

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

private theorem c4_B0b_sub_100_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11203159 11203159) (.lf 13728506 13728506)) (.spT (.lf 11184507 11184507) (.lf 13709070 13709070))) (.spC (.spT (.lf 16253852 16253852) (.lf 17374381 17659849)) (.spT (.lf 16233632 16233632) (.lf 17348968 17634435)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11165947 11165947) (.lf 13689733 13689733)) (.spT (.lf 11147476 11147476) (.lf 13670494 13670494))) (.spC (.spT (.lf 16213519 16213519) (.lf 17332005 17617372)) (.spT (.lf 16193511 16193511) (.lf 17306653 17592020)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22556113 22556113) (.lf 27606020 27606020)) (.spT (.lf 22512004 22512004) (.lf 27558805 27558805))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11129096 11129096) (.lf 13651352 13651352)) (.spT (.lf 11110804 11110804) (.lf 13632308 13632308))) (.spC (.spT (.lf 16173609 16173609) (.lf 17289744 17575360)) (.spT (.lf 16153811 16153811) (.lf 17272892 17558508)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11092600 11092600) (.lf 13613359 13613359)) (.spT (.lf 11074484 11074484) (.lf 13594505 13594505))) (.spC (.spT (.lf 16134117 16134117) (.lf 17247512 17534216)) (.spT (.lf 16114526 16114526) (.lf 17230702 17517405)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22468396 22468396) (.lf 27512155 27512155)) (.spT (.lf 22425282 22425282) (.lf 27466060 27466060))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11056455 11056455) (.lf 13575746 13575746)) (.spT (.lf 11038512 11038512) (.lf 13557081 13557081))) (.spC (.spT (.lf 16095037 16095037) (.lf 17210956 17497963)) (.spT (.lf 16075650 16075650) (.lf 17185794 17472800)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11020655 11020655) (.lf 13538509 13538509)) (.spT (.lf 11002883 11002883) (.lf 13520030 13520030))) (.spC (.spT (.lf 16056364 16056364) (.lf 17177358 17463025)) (.spT (.lf 16037177 16037177) (.lf 17152269 17437936)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22382654 22382654) (.lf 27420513 27420513)) (.spT (.lf 22340507 22340507) (.lf 27375506 27375506))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10985196 10985196) (.lf 13501643 13501643)) (.spT (.lf 10967593 10967593) (.lf 13483348 13483348))) (.spC (.spT (.lf 16018090 16018090) (.lf 17134195 17420423)) (.spT (.lf 15999102 15999102) (.lf 17109083 17395312)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10950074 10950074) (.lf 13465143 13465143)) (.spT (.lf 10932637 10932637) (.lf 13447028 13447028))) (.spC (.spT (.lf 15980211 15980211) (.lf 17092383 17377291)) (.spT (.lf 15961418 15961418) (.lf 17075684 17360591)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_100_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22298833 22298833) (.lf 27331032 27331032)) (.spT (.lf 22257625 22257625) (.lf 27287083 27287083))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_100 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11203159 11203159) (.lf 13728506 13728506)) (.spT (.lf 11184507 11184507) (.lf 13709070 13709070))) (.spC (.spT (.lf 16253852 16253852) (.lf 17374381 17659849)) (.spT (.lf 16233632 16233632) (.lf 17348968 17634435)))) (.spT (.spC (.spT (.lf 11165947 11165947) (.lf 13689733 13689733)) (.spT (.lf 11147476 11147476) (.lf 13670494 13670494))) (.spC (.spT (.lf 16213519 16213519) (.lf 17332005 17617372)) (.spT (.lf 16193511 16193511) (.lf 17306653 17592020))))) (.spC (.spT (.lf 22556113 22556113) (.lf 27606020 27606020)) (.spT (.lf 22512004 22512004) (.lf 27558805 27558805)))) (.spT (.spC (.spT (.spC (.spT (.lf 11129096 11129096) (.lf 13651352 13651352)) (.spT (.lf 11110804 11110804) (.lf 13632308 13632308))) (.spC (.spT (.lf 16173609 16173609) (.lf 17289744 17575360)) (.spT (.lf 16153811 16153811) (.lf 17272892 17558508)))) (.spT (.spC (.spT (.lf 11092600 11092600) (.lf 13613359 13613359)) (.spT (.lf 11074484 11074484) (.lf 13594505 13594505))) (.spC (.spT (.lf 16134117 16134117) (.lf 17247512 17534216)) (.spT (.lf 16114526 16114526) (.lf 17230702 17517405))))) (.spC (.spT (.lf 22468396 22468396) (.lf 27512155 27512155)) (.spT (.lf 22425282 22425282) (.lf 27466060 27466060))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11056455 11056455) (.lf 13575746 13575746)) (.spT (.lf 11038512 11038512) (.lf 13557081 13557081))) (.spC (.spT (.lf 16095037 16095037) (.lf 17210956 17497963)) (.spT (.lf 16075650 16075650) (.lf 17185794 17472800)))) (.spT (.spC (.spT (.lf 11020655 11020655) (.lf 13538509 13538509)) (.spT (.lf 11002883 11002883) (.lf 13520030 13520030))) (.spC (.spT (.lf 16056364 16056364) (.lf 17177358 17463025)) (.spT (.lf 16037177 16037177) (.lf 17152269 17437936))))) (.spC (.spT (.lf 22382654 22382654) (.lf 27420513 27420513)) (.spT (.lf 22340507 22340507) (.lf 27375506 27375506)))) (.spT (.spC (.spT (.spC (.spT (.lf 10985196 10985196) (.lf 13501643 13501643)) (.spT (.lf 10967593 10967593) (.lf 13483348 13483348))) (.spC (.spT (.lf 16018090 16018090) (.lf 17134195 17420423)) (.spT (.lf 15999102 15999102) (.lf 17109083 17395312)))) (.spT (.spC (.spT (.lf 10950074 10950074) (.lf 13465143 13465143)) (.spT (.lf 10932637 10932637) (.lf 13447028 13447028))) (.spC (.spT (.lf 15980211 15980211) (.lf 17092383 17377291)) (.spT (.lf 15961418 15961418) (.lf 17075684 17360591))))) (.spC (.spT (.lf 22298833 22298833) (.lf 27331032 27331032)) (.spT (.lf 22257625 22257625) (.lf 27287083 27287083)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩) (by decide +kernel) c4_B0b_sub_100_p0 c4_B0b_sub_100_p1) c4_B0b_sub_100_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩) (by decide +kernel) c4_B0b_sub_100_p3 c4_B0b_sub_100_p4) c4_B0b_sub_100_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩) (by decide +kernel) c4_B0b_sub_100_p6 c4_B0b_sub_100_p7) c4_B0b_sub_100_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩) (by decide +kernel) c4_B0b_sub_100_p9 c4_B0b_sub_100_p10) c4_B0b_sub_100_p11)))

private theorem c4_B0b_sub_101_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10915282 10915282) (.lf 13429002 13429002)) (.spT (.lf 10898009 10898009) (.lf 13411066 13411066))) (.spC (.spT (.lf 15942722 15942722) (.lf 17051032 17337446)) (.spT (.lf 15924122 15924122) (.lf 17034381 17320795)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10880818 10880818) (.lf 13393217 13393217)) (.spT (.lf 10863707 10863707) (.lf 13375456 13375456))) (.spC (.spT (.lf 15905617 15905617) (.lf 17017689 17308623)) (.spT (.lf 15887206 15887206) (.lf 17001078 17292012)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22216878 22216878) (.lf 27243652 27243652)) (.spT (.lf 22176584 22176584) (.lf 27200732 27200732))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10846676 10846676) (.lf 13357783 13357783)) (.spT (.lf 10829724 10829724) (.lf 13340195 13340195))) (.spC (.spT (.lf 15868890 15868890) (.lf 16978203 17264894)) (.spT (.lf 15850667 15850667) (.lf 16961630 17248322)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10812851 10812851) (.lf 13322694 13322694)) (.spT (.lf 10796057 10796057) (.lf 13305278 13305278))) (.spC (.spT (.lf 15832537 15832537) (.lf 16945179 17231761)) (.spT (.lf 15814498 15814498) (.lf 16920381 17206964)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22136738 22136738) (.lf 27158315 27158315)) (.spT (.lf 22097333 22097333) (.lf 27116395 27116395))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10779340 10779340) (.lf 13287946 13287946)) (.spT (.lf 10762701 10762701) (.lf 13270699 13270699))) (.spC (.spT (.lf 15796552 15796552) (.lf 16903805 17195294)) (.spT (.lf 15778696 15778696) (.lf 16887313 17178803)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10746139 10746139) (.lf 13253535 13253535)) (.spT (.lf 10729653 10729653) (.lf 13236454 13236454))) (.spC (.spT (.lf 15760930 15760930) (.lf 16870886 17162266)) (.spT (.lf 15743254 15743254) (.lf 16854426 17145806)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22058364 22058364) (.lf 27074965 27074965)) (.spT (.lf 22019824 22019824) (.lf 27034018 27034018))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10713243 10713243) (.lf 13219455 13219455)) (.spT (.lf 10696908 10696908) (.lf 13202538 13202538))) (.spC (.spT (.lf 15725667 15725667) (.lf 16833105 17120143)) (.spT (.lf 15708168 15708168) (.lf 16816666 17103705)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10680648 10680648) (.lf 13185703 13185703)) (.spT (.lf 10664462 10664462) (.lf 13168948 13168948))) (.spC (.spT (.lf 15690758 15690758) (.lf 16800288 17087218)) (.spT (.lf 15673434 15673434) (.lf 16775690 17062620)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_101_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21981708 21981708) (.lf 26993549 26993549)) (.spT (.lf 21944010 21944010) (.lf 26953550 26953550))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_101 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10915282 10915282) (.lf 13429002 13429002)) (.spT (.lf 10898009 10898009) (.lf 13411066 13411066))) (.spC (.spT (.lf 15942722 15942722) (.lf 17051032 17337446)) (.spT (.lf 15924122 15924122) (.lf 17034381 17320795)))) (.spT (.spC (.spT (.lf 10880818 10880818) (.lf 13393217 13393217)) (.spT (.lf 10863707 10863707) (.lf 13375456 13375456))) (.spC (.spT (.lf 15905617 15905617) (.lf 17017689 17308623)) (.spT (.lf 15887206 15887206) (.lf 17001078 17292012))))) (.spC (.spT (.lf 22216878 22216878) (.lf 27243652 27243652)) (.spT (.lf 22176584 22176584) (.lf 27200732 27200732)))) (.spT (.spC (.spT (.spC (.spT (.lf 10846676 10846676) (.lf 13357783 13357783)) (.spT (.lf 10829724 10829724) (.lf 13340195 13340195))) (.spC (.spT (.lf 15868890 15868890) (.lf 16978203 17264894)) (.spT (.lf 15850667 15850667) (.lf 16961630 17248322)))) (.spT (.spC (.spT (.lf 10812851 10812851) (.lf 13322694 13322694)) (.spT (.lf 10796057 10796057) (.lf 13305278 13305278))) (.spC (.spT (.lf 15832537 15832537) (.lf 16945179 17231761)) (.spT (.lf 15814498 15814498) (.lf 16920381 17206964))))) (.spC (.spT (.lf 22136738 22136738) (.lf 27158315 27158315)) (.spT (.lf 22097333 22097333) (.lf 27116395 27116395))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10779340 10779340) (.lf 13287946 13287946)) (.spT (.lf 10762701 10762701) (.lf 13270699 13270699))) (.spC (.spT (.lf 15796552 15796552) (.lf 16903805 17195294)) (.spT (.lf 15778696 15778696) (.lf 16887313 17178803)))) (.spT (.spC (.spT (.lf 10746139 10746139) (.lf 13253535 13253535)) (.spT (.lf 10729653 10729653) (.lf 13236454 13236454))) (.spC (.spT (.lf 15760930 15760930) (.lf 16870886 17162266)) (.spT (.lf 15743254 15743254) (.lf 16854426 17145806))))) (.spC (.spT (.lf 22058364 22058364) (.lf 27074965 27074965)) (.spT (.lf 22019824 22019824) (.lf 27034018 27034018)))) (.spT (.spC (.spT (.spC (.spT (.lf 10713243 10713243) (.lf 13219455 13219455)) (.spT (.lf 10696908 10696908) (.lf 13202538 13202538))) (.spC (.spT (.lf 15725667 15725667) (.lf 16833105 17120143)) (.spT (.lf 15708168 15708168) (.lf 16816666 17103705)))) (.spT (.spC (.spT (.lf 10680648 10680648) (.lf 13185703 13185703)) (.spT (.lf 10664462 10664462) (.lf 13168948 13168948))) (.spC (.spT (.lf 15690758 15690758) (.lf 16800288 17087218)) (.spT (.lf 15673434 15673434) (.lf 16775690 17062620))))) (.spC (.spT (.lf 21981708 21981708) (.lf 26993549 26993549)) (.spT (.lf 21944010 21944010) (.lf 26953550 26953550)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩) (by decide +kernel) c4_B0b_sub_101_p0 c4_B0b_sub_101_p1) c4_B0b_sub_101_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩) (by decide +kernel) c4_B0b_sub_101_p3 c4_B0b_sub_101_p4) c4_B0b_sub_101_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩) (by decide +kernel) c4_B0b_sub_101_p6 c4_B0b_sub_101_p7) c4_B0b_sub_101_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩) (by decide +kernel) c4_B0b_sub_101_p9 c4_B0b_sub_101_p10) c4_B0b_sub_101_p11)))

private theorem c4_B0b_sub_102_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10648349 10648349) (.lf 13152273 13152273)) (.spT (.lf 10632311 10632311) (.lf 13135679 13135679))) (.spC (.spT (.lf 15656197 15656197) (.lf 16767559 17051102)) (.spT (.lf 15639047 15639047) (.lf 16743009 17026552)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10616344 10616344) (.lf 13119163 13119163)) (.spT (.lf 10600451 10600451) (.lf 13102726 13102726))) (.spC (.spT (.lf 15621981 15621981) (.lf 16721782 17012137)) (.spT (.lf 15605001 15605001) (.lf 16705436 16995791)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21906724 21906724) (.lf 26914015 26914015)) (.spT (.lf 21869846 21869846) (.lf 26874937 26874937))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10584629 10584629) (.lf 13086367 13086367)) (.spT (.lf 10568878 10568878) (.lf 13070085 13070085))) (.spC (.spT (.lf 15588105 15588105) (.lf 16697343 16982576)) (.spT (.lf 15571293 15571293) (.lf 16672872 16958105)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10553198 10553198) (.lf 13053881 13053881)) (.spT (.lf 10537589 10537589) (.lf 13037753 13037753))) (.spC (.spT (.lf 15554564 15554564) (.lf 16656578 16941695)) (.spT (.lf 15537918 15537918) (.lf 16640304 16925421)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21833368 21833368) (.lf 26836312 26836312)) (.spT (.lf 21797288 21797288) (.lf 26798133 26798133))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10522050 10522050) (.lf 13021702 13021702)) (.spT (.lf 10506580 10506580) (.lf 13005726 13005726))) (.spC (.spT (.lf 15521354 15521354) (.lf 16624148 16908278)) (.spT (.lf 15504872 15504872) (.lf 16607906 16892036)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10491179 10491179) (.lf 12989825 12989825)) (.spT (.lf 10475847 10475847) (.lf 12973998 12973998))) (.spC (.spT (.lf 15488470 15488470) (.lf 16591624 16876846)) (.spT (.lf 15472150 15472150) (.lf 16575421 16860643)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21761598 21761598) (.lf 26760395 26760395)) (.spT (.lf 21726294 21726294) (.lf 26723090 26723090))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10460583 10460583) (.lf 12958246 12958246)) (.spT (.lf 10445386 10445386) (.lf 12942567 12942567))) (.spC (.spT (.lf 15455909 15455909) (.lf 16559313 16846008)) (.spT (.lf 15439748 15439748) (.lf 16543150 16829845)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10430257 10430257) (.lf 12926962 12926962)) (.spT (.lf 10415195 10415195) (.lf 12911429 12911429))) (.spC (.spT (.lf 15423666 15423666) (.lf 16526907 16812316)) (.spT (.lf 15407663 15407663) (.lf 16510776 16796184)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_102_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21691372 21691372) (.lf 26686214 26686214)) (.spT (.lf 21656825 21656825) (.lf 26649762 26649762))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_102 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10648349 10648349) (.lf 13152273 13152273)) (.spT (.lf 10632311 10632311) (.lf 13135679 13135679))) (.spC (.spT (.lf 15656197 15656197) (.lf 16767559 17051102)) (.spT (.lf 15639047 15639047) (.lf 16743009 17026552)))) (.spT (.spC (.spT (.lf 10616344 10616344) (.lf 13119163 13119163)) (.spT (.lf 10600451 10600451) (.lf 13102726 13102726))) (.spC (.spT (.lf 15621981 15621981) (.lf 16721782 17012137)) (.spT (.lf 15605001 15605001) (.lf 16705436 16995791))))) (.spC (.spT (.lf 21906724 21906724) (.lf 26914015 26914015)) (.spT (.lf 21869846 21869846) (.lf 26874937 26874937)))) (.spT (.spC (.spT (.spC (.spT (.lf 10584629 10584629) (.lf 13086367 13086367)) (.spT (.lf 10568878 10568878) (.lf 13070085 13070085))) (.spC (.spT (.lf 15588105 15588105) (.lf 16697343 16982576)) (.spT (.lf 15571293 15571293) (.lf 16672872 16958105)))) (.spT (.spC (.spT (.lf 10553198 10553198) (.lf 13053881 13053881)) (.spT (.lf 10537589 10537589) (.lf 13037753 13037753))) (.spC (.spT (.lf 15554564 15554564) (.lf 16656578 16941695)) (.spT (.lf 15537918 15537918) (.lf 16640304 16925421))))) (.spC (.spT (.lf 21833368 21833368) (.lf 26836312 26836312)) (.spT (.lf 21797288 21797288) (.lf 26798133 26798133))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10522050 10522050) (.lf 13021702 13021702)) (.spT (.lf 10506580 10506580) (.lf 13005726 13005726))) (.spC (.spT (.lf 15521354 15521354) (.lf 16624148 16908278)) (.spT (.lf 15504872 15504872) (.lf 16607906 16892036)))) (.spT (.spC (.spT (.lf 10491179 10491179) (.lf 12989825 12989825)) (.spT (.lf 10475847 10475847) (.lf 12973998 12973998))) (.spC (.spT (.lf 15488470 15488470) (.lf 16591624 16876846)) (.spT (.lf 15472150 15472150) (.lf 16575421 16860643))))) (.spC (.spT (.lf 21761598 21761598) (.lf 26760395 26760395)) (.spT (.lf 21726294 21726294) (.lf 26723090 26723090)))) (.spT (.spC (.spT (.spC (.spT (.lf 10460583 10460583) (.lf 12958246 12958246)) (.spT (.lf 10445386 10445386) (.lf 12942567 12942567))) (.spC (.spT (.lf 15455909 15455909) (.lf 16559313 16846008)) (.spT (.lf 15439748 15439748) (.lf 16543150 16829845)))) (.spT (.spC (.spT (.lf 10430257 10430257) (.lf 12926962 12926962)) (.spT (.lf 10415195 10415195) (.lf 12911429 12911429))) (.spC (.spT (.lf 15423666 15423666) (.lf 16526907 16812316)) (.spT (.lf 15407663 15407663) (.lf 16510776 16796184))))) (.spC (.spT (.lf 21691372 21691372) (.lf 26686214 26686214)) (.spT (.lf 21656825 21656825) (.lf 26649762 26649762)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩) (by decide +kernel) c4_B0b_sub_102_p0 c4_B0b_sub_102_p1) c4_B0b_sub_102_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩) (by decide +kernel) c4_B0b_sub_102_p3 c4_B0b_sub_102_p4) c4_B0b_sub_102_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩) (by decide +kernel) c4_B0b_sub_102_p6 c4_B0b_sub_102_p7) c4_B0b_sub_102_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩) (by decide +kernel) c4_B0b_sub_102_p9 c4_B0b_sub_102_p10) c4_B0b_sub_102_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11203159 11203159) (.lf 13728506 13728506)) (.spT (.lf 11184507 11184507) (.lf 13709070 13709070))) (.spC (.spT (.lf 16253852 16253852) (.lf 17374381 17659849)) (.spT (.lf 16233632 16233632) (.lf 17348968 17634435)))) (.spT (.spC (.spT (.lf 11165947 11165947) (.lf 13689733 13689733)) (.spT (.lf 11147476 11147476) (.lf 13670494 13670494))) (.spC (.spT (.lf 16213519 16213519) (.lf 17332005 17617372)) (.spT (.lf 16193511 16193511) (.lf 17306653 17592020))))) (.spC (.spT (.lf 22556113 22556113) (.lf 27606020 27606020)) (.spT (.lf 22512004 22512004) (.lf 27558805 27558805)))) (.spT (.spC (.spT (.spC (.spT (.lf 11129096 11129096) (.lf 13651352 13651352)) (.spT (.lf 11110804 11110804) (.lf 13632308 13632308))) (.spC (.spT (.lf 16173609 16173609) (.lf 17289744 17575360)) (.spT (.lf 16153811 16153811) (.lf 17272892 17558508)))) (.spT (.spC (.spT (.lf 11092600 11092600) (.lf 13613359 13613359)) (.spT (.lf 11074484 11074484) (.lf 13594505 13594505))) (.spC (.spT (.lf 16134117 16134117) (.lf 17247512 17534216)) (.spT (.lf 16114526 16114526) (.lf 17230702 17517405))))) (.spC (.spT (.lf 22468396 22468396) (.lf 27512155 27512155)) (.spT (.lf 22425282 22425282) (.lf 27466060 27466060))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11056455 11056455) (.lf 13575746 13575746)) (.spT (.lf 11038512 11038512) (.lf 13557081 13557081))) (.spC (.spT (.lf 16095037 16095037) (.lf 17210956 17497963)) (.spT (.lf 16075650 16075650) (.lf 17185794 17472800)))) (.spT (.spC (.spT (.lf 11020655 11020655) (.lf 13538509 13538509)) (.spT (.lf 11002883 11002883) (.lf 13520030 13520030))) (.spC (.spT (.lf 16056364 16056364) (.lf 17177358 17463025)) (.spT (.lf 16037177 16037177) (.lf 17152269 17437936))))) (.spC (.spT (.lf 22382654 22382654) (.lf 27420513 27420513)) (.spT (.lf 22340507 22340507) (.lf 27375506 27375506)))) (.spT (.spC (.spT (.spC (.spT (.lf 10985196 10985196) (.lf 13501643 13501643)) (.spT (.lf 10967593 10967593) (.lf 13483348 13483348))) (.spC (.spT (.lf 16018090 16018090) (.lf 17134195 17420423)) (.spT (.lf 15999102 15999102) (.lf 17109083 17395312)))) (.spT (.spC (.spT (.lf 10950074 10950074) (.lf 13465143 13465143)) (.spT (.lf 10932637 10932637) (.lf 13447028 13447028))) (.spC (.spT (.lf 15980211 15980211) (.lf 17092383 17377291)) (.spT (.lf 15961418 15961418) (.lf 17075684 17360591))))) (.spC (.spT (.lf 22298833 22298833) (.lf 27331032 27331032)) (.spT (.lf 22257625 22257625) (.lf 27287083 27287083)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10915282 10915282) (.lf 13429002 13429002)) (.spT (.lf 10898009 10898009) (.lf 13411066 13411066))) (.spC (.spT (.lf 15942722 15942722) (.lf 17051032 17337446)) (.spT (.lf 15924122 15924122) (.lf 17034381 17320795)))) (.spT (.spC (.spT (.lf 10880818 10880818) (.lf 13393217 13393217)) (.spT (.lf 10863707 10863707) (.lf 13375456 13375456))) (.spC (.spT (.lf 15905617 15905617) (.lf 17017689 17308623)) (.spT (.lf 15887206 15887206) (.lf 17001078 17292012))))) (.spC (.spT (.lf 22216878 22216878) (.lf 27243652 27243652)) (.spT (.lf 22176584 22176584) (.lf 27200732 27200732)))) (.spT (.spC (.spT (.spC (.spT (.lf 10846676 10846676) (.lf 13357783 13357783)) (.spT (.lf 10829724 10829724) (.lf 13340195 13340195))) (.spC (.spT (.lf 15868890 15868890) (.lf 16978203 17264894)) (.spT (.lf 15850667 15850667) (.lf 16961630 17248322)))) (.spT (.spC (.spT (.lf 10812851 10812851) (.lf 13322694 13322694)) (.spT (.lf 10796057 10796057) (.lf 13305278 13305278))) (.spC (.spT (.lf 15832537 15832537) (.lf 16945179 17231761)) (.spT (.lf 15814498 15814498) (.lf 16920381 17206964))))) (.spC (.spT (.lf 22136738 22136738) (.lf 27158315 27158315)) (.spT (.lf 22097333 22097333) (.lf 27116395 27116395))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10779340 10779340) (.lf 13287946 13287946)) (.spT (.lf 10762701 10762701) (.lf 13270699 13270699))) (.spC (.spT (.lf 15796552 15796552) (.lf 16903805 17195294)) (.spT (.lf 15778696 15778696) (.lf 16887313 17178803)))) (.spT (.spC (.spT (.lf 10746139 10746139) (.lf 13253535 13253535)) (.spT (.lf 10729653 10729653) (.lf 13236454 13236454))) (.spC (.spT (.lf 15760930 15760930) (.lf 16870886 17162266)) (.spT (.lf 15743254 15743254) (.lf 16854426 17145806))))) (.spC (.spT (.lf 22058364 22058364) (.lf 27074965 27074965)) (.spT (.lf 22019824 22019824) (.lf 27034018 27034018)))) (.spT (.spC (.spT (.spC (.spT (.lf 10713243 10713243) (.lf 13219455 13219455)) (.spT (.lf 10696908 10696908) (.lf 13202538 13202538))) (.spC (.spT (.lf 15725667 15725667) (.lf 16833105 17120143)) (.spT (.lf 15708168 15708168) (.lf 16816666 17103705)))) (.spT (.spC (.spT (.lf 10680648 10680648) (.lf 13185703 13185703)) (.spT (.lf 10664462 10664462) (.lf 13168948 13168948))) (.spC (.spT (.lf 15690758 15690758) (.lf 16800288 17087218)) (.spT (.lf 15673434 15673434) (.lf 16775690 17062620))))) (.spC (.spT (.lf 21981708 21981708) (.lf 26993549 26993549)) (.spT (.lf 21944010 21944010) (.lf 26953550 26953550)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10648349 10648349) (.lf 13152273 13152273)) (.spT (.lf 10632311 10632311) (.lf 13135679 13135679))) (.spC (.spT (.lf 15656197 15656197) (.lf 16767559 17051102)) (.spT (.lf 15639047 15639047) (.lf 16743009 17026552)))) (.spT (.spC (.spT (.lf 10616344 10616344) (.lf 13119163 13119163)) (.spT (.lf 10600451 10600451) (.lf 13102726 13102726))) (.spC (.spT (.lf 15621981 15621981) (.lf 16721782 17012137)) (.spT (.lf 15605001 15605001) (.lf 16705436 16995791))))) (.spC (.spT (.lf 21906724 21906724) (.lf 26914015 26914015)) (.spT (.lf 21869846 21869846) (.lf 26874937 26874937)))) (.spT (.spC (.spT (.spC (.spT (.lf 10584629 10584629) (.lf 13086367 13086367)) (.spT (.lf 10568878 10568878) (.lf 13070085 13070085))) (.spC (.spT (.lf 15588105 15588105) (.lf 16697343 16982576)) (.spT (.lf 15571293 15571293) (.lf 16672872 16958105)))) (.spT (.spC (.spT (.lf 10553198 10553198) (.lf 13053881 13053881)) (.spT (.lf 10537589 10537589) (.lf 13037753 13037753))) (.spC (.spT (.lf 15554564 15554564) (.lf 16656578 16941695)) (.spT (.lf 15537918 15537918) (.lf 16640304 16925421))))) (.spC (.spT (.lf 21833368 21833368) (.lf 26836312 26836312)) (.spT (.lf 21797288 21797288) (.lf 26798133 26798133))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10522050 10522050) (.lf 13021702 13021702)) (.spT (.lf 10506580 10506580) (.lf 13005726 13005726))) (.spC (.spT (.lf 15521354 15521354) (.lf 16624148 16908278)) (.spT (.lf 15504872 15504872) (.lf 16607906 16892036)))) (.spT (.spC (.spT (.lf 10491179 10491179) (.lf 12989825 12989825)) (.spT (.lf 10475847 10475847) (.lf 12973998 12973998))) (.spC (.spT (.lf 15488470 15488470) (.lf 16591624 16876846)) (.spT (.lf 15472150 15472150) (.lf 16575421 16860643))))) (.spC (.spT (.lf 21761598 21761598) (.lf 26760395 26760395)) (.spT (.lf 21726294 21726294) (.lf 26723090 26723090)))) (.spT (.spC (.spT (.spC (.spT (.lf 10460583 10460583) (.lf 12958246 12958246)) (.spT (.lf 10445386 10445386) (.lf 12942567 12942567))) (.spC (.spT (.lf 15455909 15455909) (.lf 16559313 16846008)) (.spT (.lf 15439748 15439748) (.lf 16543150 16829845)))) (.spT (.spC (.spT (.lf 10430257 10430257) (.lf 12926962 12926962)) (.spT (.lf 10415195 10415195) (.lf 12911429 12911429))) (.spC (.spT (.lf 15423666 15423666) (.lf 16526907 16812316)) (.spT (.lf 15407663 15407663) (.lf 16510776 16796184))))) (.spC (.spT (.lf 21691372 21691372) (.lf 26686214 26686214)) (.spT (.lf 21656825 21656825) (.lf 26649762 26649762)))))) = true) :=
  ⟨c4_B0b_sub_100, c4_B0b_sub_101, c4_B0b_sub_102⟩

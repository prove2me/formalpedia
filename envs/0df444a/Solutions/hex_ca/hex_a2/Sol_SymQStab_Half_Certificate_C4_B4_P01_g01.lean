-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:38.646841+00:00
-- url     : https://prove2.me/submissions/5bed628c-0718-4239-948c-87884e458259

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_28_p0 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11675984 15131352) (.lf 13967533 18077629)) (.spT (.lf 11641727 15085356) (.lf 13926552 18022988))) (.lf 18458422 23911159)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p1 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11610119 15038293) (.lf 13888740 17967949)) (.spT (.lf 11581829 14998053) (.lf 13854898 17920570))) (.lf 22839430 29692628)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p2 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11553627 14953054) (.lf 13821161 17868455)) (.spT (.lf 11519779 14907606) (.lf 13780670 17814466))) (.lf 22844303 29585867)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p3 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11497345 14869391) (.lf 13753833 17770590)) (.spT (.lf 11463628 14824120) (.lf 13713499 17716811))) (.lf 22755241 29455765)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p4 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11443132 14791504) (.lf 13688981 17679024)) (.spT (.lf 11409705 14746623) (.lf 13648993 17625707))) (.lf 22748322 29426399)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p5 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11381869 14702748) (.lf 13615693 17574808)) (.spT (.lf 11306578 14562336) (.lf 13589126 17534958))) (.lf 22670683 29308658)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p6 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11273582 14513208) (.lf 13549469 17477154)) (.spT (.lf 11251541 14479268) (.lf 13522979 17437420))) (.lf 22675162 29273890)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p7 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11225764 14432528) (.lf 13491998 17383902)) (.spT (.lf 11198437 14400300) (.lf 13459154 17344490))) (.lf 22608796 29177131)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p8 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11165505 14367246) (.lf 13419574 17302778)) (.spT (.lf 11091400 14320605) (.lf 13393389 17250408))) (.lf 22531312 29068681)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p9 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11064348 14232942) (.lf 13360722 17207791)) (.spT (.lf 11042717 14199577) (.lf 13334602 17168610))) (.lf 22476357 28984178)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p10 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11017139 14158383) (.lf 13303715 17120538)) (.spT (.lf 10995684 14125289) (.lf 13277807 17081676))) (.lf 22480436 28888323)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p11 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10963533 14041183) (.lf 13238983 17040640)) (.spT (.lf 10942141 14053443) (.lf 13213151 16995433))) (.lf 22414703 28923298)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p12 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10869338 13968523) (.lf 13187444 16956303)) (.spT (.lf 10848109 13929284) (.lf 13161687 16911229))) (.lf 22349247 28836457)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p13 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10775630 13891542) (.lf 13136006 16867668)) (.spT (.lf 10744029 13861747) (.lf 13097484 16829146))) (.lf 22283834 28732312)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p14 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10723117 13828642) (.lf 13071990 16790265)) (.spT (.lf 10691609 13798935) (.lf 13033580 16751855))) (.lf 22218676 28645823)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_28_p15 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10682884 13756951) (.lf 13022945 16707462)) (.spT (.lf 10651769 13676891) (.lf 12985014 16669531))) (.lf 22175323 28565309)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_28 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11675984 15131352) (.lf 13967533 18077629)) (.spT (.lf 11641727 15085356) (.lf 13926552 18022988))) (.lf 18458422 23911159)) (.spT (.spC (.spT (.lf 11610119 15038293) (.lf 13888740 17967949)) (.spT (.lf 11581829 14998053) (.lf 13854898 17920570))) (.lf 22839430 29692628))) (.spC (.spT (.spC (.spT (.lf 11553627 14953054) (.lf 13821161 17868455)) (.spT (.lf 11519779 14907606) (.lf 13780670 17814466))) (.lf 22844303 29585867)) (.spT (.spC (.spT (.lf 11497345 14869391) (.lf 13753833 17770590)) (.spT (.lf 11463628 14824120) (.lf 13713499 17716811))) (.lf 22755241 29455765)))) (.spC (.spC (.spT (.spC (.spT (.lf 11443132 14791504) (.lf 13688981 17679024)) (.spT (.lf 11409705 14746623) (.lf 13648993 17625707))) (.lf 22748322 29426399)) (.spT (.spC (.spT (.lf 11381869 14702748) (.lf 13615693 17574808)) (.spT (.lf 11306578 14562336) (.lf 13589126 17534958))) (.lf 22670683 29308658))) (.spC (.spT (.spC (.spT (.lf 11273582 14513208) (.lf 13549469 17477154)) (.spT (.lf 11251541 14479268) (.lf 13522979 17437420))) (.lf 22675162 29273890)) (.spT (.spC (.spT (.lf 11225764 14432528) (.lf 13491998 17383902)) (.spT (.lf 11198437 14400300) (.lf 13459154 17344490))) (.lf 22608796 29177131))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11165505 14367246) (.lf 13419574 17302778)) (.spT (.lf 11091400 14320605) (.lf 13393389 17250408))) (.lf 22531312 29068681)) (.spT (.spC (.spT (.lf 11064348 14232942) (.lf 13360722 17207791)) (.spT (.lf 11042717 14199577) (.lf 13334602 17168610))) (.lf 22476357 28984178))) (.spC (.spT (.spC (.spT (.lf 11017139 14158383) (.lf 13303715 17120538)) (.spT (.lf 10995684 14125289) (.lf 13277807 17081676))) (.lf 22480436 28888323)) (.spT (.spC (.spT (.lf 10963533 14041183) (.lf 13238983 17040640)) (.spT (.lf 10942141 14053443) (.lf 13213151 16995433))) (.lf 22414703 28923298)))) (.spC (.spC (.spT (.spC (.spT (.lf 10869338 13968523) (.lf 13187444 16956303)) (.spT (.lf 10848109 13929284) (.lf 13161687 16911229))) (.lf 22349247 28836457)) (.spT (.spC (.spT (.lf 10775630 13891542) (.lf 13136006 16867668)) (.spT (.lf 10744029 13861747) (.lf 13097484 16829146))) (.lf 22283834 28732312))) (.spC (.spT (.spC (.spT (.lf 10723117 13828642) (.lf 13071990 16790265)) (.spT (.lf 10691609 13798935) (.lf 13033580 16751855))) (.lf 22218676 28645823)) (.spT (.spC (.spT (.lf 10682884 13756951) (.lf 13022945 16707462)) (.spT (.lf 10651769 13676891) (.lf 12985014 16669531))) (.lf 22175323 28565309)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) c4_B4_sub_28_p0 c4_B4_sub_28_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) c4_B4_sub_28_p2 c4_B4_sub_28_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) c4_B4_sub_28_p4 c4_B4_sub_28_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B4_sub_28_p6 c4_B4_sub_28_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B4_sub_28_p8 c4_B4_sub_28_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B4_sub_28_p10 c4_B4_sub_28_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B4_sub_28_p12 c4_B4_sub_28_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B4_sub_28_p14 c4_B4_sub_28_p15))))

private theorem c4_B4_sub_29_p0 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10632396 13699259) (.lf 12961397 16635826)) (.spT (.lf 10611710 13566083) (.lf 12936180 16598001))) (.lf 22250810 28541876)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p1 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10585828 13533345) (.lf 12904629 16557867)) (.spT (.lf 10570352 13500034) (.lf 12885762 16520134))) (.lf 22196539 28458695)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p2 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10554860 13528934) (.lf 12866877 16494347)) (.spT (.lf 10523998 13487442) (.lf 12829255 16444184))) (.lf 22131605 28441209)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p3 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10453457 13408342) (.lf 12804234 16409335)) (.spT (.lf 10438137 13381465) (.lf 12785469 16378059))) (.lf 22077652 28358347)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p4 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10412801 13343944) (.lf 12754436 16333265)) (.spT (.lf 10392424 13318594) (.lf 12729476 16302065))) (.lf 22024065 28284475)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p5 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10377253 13288376) (.lf 12710893 16267492)) (.spT (.lf 10346761 13247332) (.lf 12673545 16217694))) (.lf 21970374 28202016)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p6 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10331674 13207195) (.lf 12655065 16197943)) (.spT (.lf 10272150 13148180) (.lf 12642646 16160685))) (.lf 21916809 28128208)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p7 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10267291 13134557) (.lf 12606362 16113795)) (.spT (.lf 10222741 13091253) (.lf 12581836 16089269))) (.lf 22009048 28192452)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p8 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10207536 13067167) (.lf 12563122 16060723)) (.spT (.lf 10187658 13036298) (.lf 12538656 16024025))) (.lf 21954914 28109671)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p9 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10167780 13007222) (.lf 12514190 15989118)) (.spT (.lf 10128494 12956657) (.lf 12495877 15958596))) (.lf 21912075 28038974)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p10 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10108702 12912353) (.lf 12471459 15932784)) (.spT (.lf 10093894 12880240) (.lf 12453190 15896247))) (.lf 21858578 27965400)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p11 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10074201 12856897) (.lf 12428894 15867020)) (.spT (.lf 10035176 12824831) (.lf 12410652 15830536))) (.lf 21826606 27906359)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p12 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10020588 12800566) (.lf 12392611 15801902)) (.spT (.lf 10000978 12776125) (.lf 12368359 15771587))) (.lf 21762888 27830346)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p13 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9981464 12699303) (.lf 12344226 15737140)) (.spT (.lf 9961892 12687106) (.lf 12320021 15718987))) (.lf 21720424 27760267)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p14 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9947285 12653263) (.lf 12301957 15680697)) (.spT (.lf 9932714 12627663) (.lf 12283936 15650663))) (.lf 21744540 27765142)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_29_p15 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 9913333 12601564) (.lf 9913333 12601564)) (.lf 12259968 15618665)) (.spT (.spC (.lf 9850970 12576014) (.lf 9850970 12576014)) (.lf 12241982 15588690))) (.lf 21768479 27703511)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_29 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10632396 13699259) (.lf 12961397 16635826)) (.spT (.lf 10611710 13566083) (.lf 12936180 16598001))) (.lf 22250810 28541876)) (.spT (.spC (.spT (.lf 10585828 13533345) (.lf 12904629 16557867)) (.spT (.lf 10570352 13500034) (.lf 12885762 16520134))) (.lf 22196539 28458695))) (.spC (.spT (.spC (.spT (.lf 10554860 13528934) (.lf 12866877 16494347)) (.spT (.lf 10523998 13487442) (.lf 12829255 16444184))) (.lf 22131605 28441209)) (.spT (.spC (.spT (.lf 10453457 13408342) (.lf 12804234 16409335)) (.spT (.lf 10438137 13381465) (.lf 12785469 16378059))) (.lf 22077652 28358347)))) (.spC (.spC (.spT (.spC (.spT (.lf 10412801 13343944) (.lf 12754436 16333265)) (.spT (.lf 10392424 13318594) (.lf 12729476 16302065))) (.lf 22024065 28284475)) (.spT (.spC (.spT (.lf 10377253 13288376) (.lf 12710893 16267492)) (.spT (.lf 10346761 13247332) (.lf 12673545 16217694))) (.lf 21970374 28202016))) (.spC (.spT (.spC (.spT (.lf 10331674 13207195) (.lf 12655065 16197943)) (.spT (.lf 10272150 13148180) (.lf 12642646 16160685))) (.lf 21916809 28128208)) (.spT (.spC (.spT (.lf 10267291 13134557) (.lf 12606362 16113795)) (.spT (.lf 10222741 13091253) (.lf 12581836 16089269))) (.lf 22009048 28192452))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10207536 13067167) (.lf 12563122 16060723)) (.spT (.lf 10187658 13036298) (.lf 12538656 16024025))) (.lf 21954914 28109671)) (.spT (.spC (.spT (.lf 10167780 13007222) (.lf 12514190 15989118)) (.spT (.lf 10128494 12956657) (.lf 12495877 15958596))) (.lf 21912075 28038974))) (.spC (.spT (.spC (.spT (.lf 10108702 12912353) (.lf 12471459 15932784)) (.spT (.lf 10093894 12880240) (.lf 12453190 15896247))) (.lf 21858578 27965400)) (.spT (.spC (.spT (.lf 10074201 12856897) (.lf 12428894 15867020)) (.spT (.lf 10035176 12824831) (.lf 12410652 15830536))) (.lf 21826606 27906359)))) (.spC (.spC (.spT (.spC (.spT (.lf 10020588 12800566) (.lf 12392611 15801902)) (.spT (.lf 10000978 12776125) (.lf 12368359 15771587))) (.lf 21762888 27830346)) (.spT (.spC (.spT (.lf 9981464 12699303) (.lf 12344226 15737140)) (.spT (.lf 9961892 12687106) (.lf 12320021 15718987))) (.lf 21720424 27760267))) (.spC (.spT (.spC (.spT (.lf 9947285 12653263) (.lf 12301957 15680697)) (.spT (.lf 9932714 12627663) (.lf 12283936 15650663))) (.lf 21744540 27765142)) (.spT (.spC (.spT (.spC (.lf 9913333 12601564) (.lf 9913333 12601564)) (.lf 12259968 15618665)) (.spT (.spC (.lf 9850970 12576014) (.lf 9850970 12576014)) (.lf 12241982 15588690))) (.lf 21768479 27703511)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B4_sub_29_p0 c4_B4_sub_29_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B4_sub_29_p2 c4_B4_sub_29_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B4_sub_29_p4 c4_B4_sub_29_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B4_sub_29_p6 c4_B4_sub_29_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B4_sub_29_p8 c4_B4_sub_29_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B4_sub_29_p10 c4_B4_sub_29_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B4_sub_29_p12 c4_B4_sub_29_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B4_sub_29_p14 c4_B4_sub_29_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11675984 15131352) (.lf 13967533 18077629)) (.spT (.lf 11641727 15085356) (.lf 13926552 18022988))) (.lf 18458422 23911159)) (.spT (.spC (.spT (.lf 11610119 15038293) (.lf 13888740 17967949)) (.spT (.lf 11581829 14998053) (.lf 13854898 17920570))) (.lf 22839430 29692628))) (.spC (.spT (.spC (.spT (.lf 11553627 14953054) (.lf 13821161 17868455)) (.spT (.lf 11519779 14907606) (.lf 13780670 17814466))) (.lf 22844303 29585867)) (.spT (.spC (.spT (.lf 11497345 14869391) (.lf 13753833 17770590)) (.spT (.lf 11463628 14824120) (.lf 13713499 17716811))) (.lf 22755241 29455765)))) (.spC (.spC (.spT (.spC (.spT (.lf 11443132 14791504) (.lf 13688981 17679024)) (.spT (.lf 11409705 14746623) (.lf 13648993 17625707))) (.lf 22748322 29426399)) (.spT (.spC (.spT (.lf 11381869 14702748) (.lf 13615693 17574808)) (.spT (.lf 11306578 14562336) (.lf 13589126 17534958))) (.lf 22670683 29308658))) (.spC (.spT (.spC (.spT (.lf 11273582 14513208) (.lf 13549469 17477154)) (.spT (.lf 11251541 14479268) (.lf 13522979 17437420))) (.lf 22675162 29273890)) (.spT (.spC (.spT (.lf 11225764 14432528) (.lf 13491998 17383902)) (.spT (.lf 11198437 14400300) (.lf 13459154 17344490))) (.lf 22608796 29177131))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11165505 14367246) (.lf 13419574 17302778)) (.spT (.lf 11091400 14320605) (.lf 13393389 17250408))) (.lf 22531312 29068681)) (.spT (.spC (.spT (.lf 11064348 14232942) (.lf 13360722 17207791)) (.spT (.lf 11042717 14199577) (.lf 13334602 17168610))) (.lf 22476357 28984178))) (.spC (.spT (.spC (.spT (.lf 11017139 14158383) (.lf 13303715 17120538)) (.spT (.lf 10995684 14125289) (.lf 13277807 17081676))) (.lf 22480436 28888323)) (.spT (.spC (.spT (.lf 10963533 14041183) (.lf 13238983 17040640)) (.spT (.lf 10942141 14053443) (.lf 13213151 16995433))) (.lf 22414703 28923298)))) (.spC (.spC (.spT (.spC (.spT (.lf 10869338 13968523) (.lf 13187444 16956303)) (.spT (.lf 10848109 13929284) (.lf 13161687 16911229))) (.lf 22349247 28836457)) (.spT (.spC (.spT (.lf 10775630 13891542) (.lf 13136006 16867668)) (.spT (.lf 10744029 13861747) (.lf 13097484 16829146))) (.lf 22283834 28732312))) (.spC (.spT (.spC (.spT (.lf 10723117 13828642) (.lf 13071990 16790265)) (.spT (.lf 10691609 13798935) (.lf 13033580 16751855))) (.lf 22218676 28645823)) (.spT (.spC (.spT (.lf 10682884 13756951) (.lf 13022945 16707462)) (.spT (.lf 10651769 13676891) (.lf 12985014 16669531))) (.lf 22175323 28565309)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10632396 13699259) (.lf 12961397 16635826)) (.spT (.lf 10611710 13566083) (.lf 12936180 16598001))) (.lf 22250810 28541876)) (.spT (.spC (.spT (.lf 10585828 13533345) (.lf 12904629 16557867)) (.spT (.lf 10570352 13500034) (.lf 12885762 16520134))) (.lf 22196539 28458695))) (.spC (.spT (.spC (.spT (.lf 10554860 13528934) (.lf 12866877 16494347)) (.spT (.lf 10523998 13487442) (.lf 12829255 16444184))) (.lf 22131605 28441209)) (.spT (.spC (.spT (.lf 10453457 13408342) (.lf 12804234 16409335)) (.spT (.lf 10438137 13381465) (.lf 12785469 16378059))) (.lf 22077652 28358347)))) (.spC (.spC (.spT (.spC (.spT (.lf 10412801 13343944) (.lf 12754436 16333265)) (.spT (.lf 10392424 13318594) (.lf 12729476 16302065))) (.lf 22024065 28284475)) (.spT (.spC (.spT (.lf 10377253 13288376) (.lf 12710893 16267492)) (.spT (.lf 10346761 13247332) (.lf 12673545 16217694))) (.lf 21970374 28202016))) (.spC (.spT (.spC (.spT (.lf 10331674 13207195) (.lf 12655065 16197943)) (.spT (.lf 10272150 13148180) (.lf 12642646 16160685))) (.lf 21916809 28128208)) (.spT (.spC (.spT (.lf 10267291 13134557) (.lf 12606362 16113795)) (.spT (.lf 10222741 13091253) (.lf 12581836 16089269))) (.lf 22009048 28192452))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10207536 13067167) (.lf 12563122 16060723)) (.spT (.lf 10187658 13036298) (.lf 12538656 16024025))) (.lf 21954914 28109671)) (.spT (.spC (.spT (.lf 10167780 13007222) (.lf 12514190 15989118)) (.spT (.lf 10128494 12956657) (.lf 12495877 15958596))) (.lf 21912075 28038974))) (.spC (.spT (.spC (.spT (.lf 10108702 12912353) (.lf 12471459 15932784)) (.spT (.lf 10093894 12880240) (.lf 12453190 15896247))) (.lf 21858578 27965400)) (.spT (.spC (.spT (.lf 10074201 12856897) (.lf 12428894 15867020)) (.spT (.lf 10035176 12824831) (.lf 12410652 15830536))) (.lf 21826606 27906359)))) (.spC (.spC (.spT (.spC (.spT (.lf 10020588 12800566) (.lf 12392611 15801902)) (.spT (.lf 10000978 12776125) (.lf 12368359 15771587))) (.lf 21762888 27830346)) (.spT (.spC (.spT (.lf 9981464 12699303) (.lf 12344226 15737140)) (.spT (.lf 9961892 12687106) (.lf 12320021 15718987))) (.lf 21720424 27760267))) (.spC (.spT (.spC (.spT (.lf 9947285 12653263) (.lf 12301957 15680697)) (.spT (.lf 9932714 12627663) (.lf 12283936 15650663))) (.lf 21744540 27765142)) (.spT (.spC (.spT (.spC (.lf 9913333 12601564) (.lf 9913333 12601564)) (.lf 12259968 15618665)) (.spT (.spC (.lf 9850970 12576014) (.lf 9850970 12576014)) (.lf 12241982 15588690))) (.lf 21768479 27703511)))))) = true) :=
  ⟨c4_B4_sub_28, c4_B4_sub_29⟩

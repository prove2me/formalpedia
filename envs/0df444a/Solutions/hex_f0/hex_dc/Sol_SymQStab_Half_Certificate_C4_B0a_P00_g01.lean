-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:25.236511+00:00
-- url     : https://prove2.me/submissions/985a0cf8-30e9-4991-887f-10e8fcee9c92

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_4_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13161508 13161508) (.lf 15147432 15217678)) (.spT (.lf 13094751 13094751) (.lf 15088436 15151307))) (.lf 19140670 19248300)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13028859 13028859) (.lf 15022297 15083466)) (.spT (.lf 12963815 12963815) (.lf 14963674 15024842))) (.lf 19019585 19117901)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12899602 12899602) (.lf 14889452 14951558)) (.spT (.lf 12836206 12836206) (.lf 14824275 14893623))) (.lf 18889892 18988208)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12773610 12773610) (.lf 14766431 14828086)) (.spT (.lf 12711799 12711799) (.lf 14708862 14770517))) (.lf 22868018 22868018)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12650759 12650759) (.lf 14650953 14712590)) (.spT (.lf 12590475 12590475) (.lf 14586757 14648394))) (.lf 22750266 22750266)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p5 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12530933 12530933) (.lf 14521921 14583788)) (.spT (.lf 12472119 12472119) (.lf 14465360 14527228))) (.lf 22635598 22635598)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p6 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12414021 12414021) (.lf 14409066 14471162)) (.spT (.lf 12356624 12356624) (.lf 14359889 14414959))) (.lf 22523897 22523897)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p7 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12299917 12299917) (.lf 14301906 14358276)) (.spT (.lf 12243887 12243887) (.lf 14246311 14302680))) (.lf 22415057 22415057)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p8 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12188522 12188522) (.lf 14192114 14249100)) (.spT (.lf 12133810 12133810) (.lf 14136838 14193824))) (.lf 22308974 22308974)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p9 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12079739 12079739) (.lf 14081643 14136869)) (.spT (.lf 12026299 12026299) (.lf 14026690 14088785))) (.lf 22205550 22205550)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p10 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11973478 11973478) (.lf 13977781 14034170)) (.spT (.lf 11921265 11921265) (.lf 13930099 13979675))) (.lf 22104690 22104690)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p11 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11869651 11869651) (.lf 13874693 13928468)) (.spT (.lf 11818625 11818625) (.lf 13827362 13881137))) (.lf 22006306 22006306)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p12 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11768176 11768176) (.lf 13773508 13827424)) (.spT (.lf 11718295 11718295) (.lf 13713009 13780369))) (.lf 21910313 21910313)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p13 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11668973 11668973) (.lf 13672991 13728735)) (.spT (.lf 11620200 11620200) (.lf 13632894 13688638))) (.lf 21816628 21816628)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p14 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11571967 11571967) (.lf 13577442 13631964)) (.spT (.lf 11524265 11524265) (.lf 13537742 13592264))) (.lf 21725174 21725174)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_4_p15 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11477086 11477086) (.lf 13477047 13536945)) (.spT (.lf 11430420 11430420) (.lf 13444208 13490971))) (.lf 21635877 21635877)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13161508 13161508) (.lf 15147432 15217678)) (.spT (.lf 13094751 13094751) (.lf 15088436 15151307))) (.lf 19140670 19248300)) (.spT (.spC (.spT (.lf 13028859 13028859) (.lf 15022297 15083466)) (.spT (.lf 12963815 12963815) (.lf 14963674 15024842))) (.lf 19019585 19117901))) (.spC (.spT (.spC (.spT (.lf 12899602 12899602) (.lf 14889452 14951558)) (.spT (.lf 12836206 12836206) (.lf 14824275 14893623))) (.lf 18889892 18988208)) (.spT (.spC (.spT (.lf 12773610 12773610) (.lf 14766431 14828086)) (.spT (.lf 12711799 12711799) (.lf 14708862 14770517))) (.lf 22868018 22868018)))) (.spC (.spC (.spT (.spC (.spT (.lf 12650759 12650759) (.lf 14650953 14712590)) (.spT (.lf 12590475 12590475) (.lf 14586757 14648394))) (.lf 22750266 22750266)) (.spT (.spC (.spT (.lf 12530933 12530933) (.lf 14521921 14583788)) (.spT (.lf 12472119 12472119) (.lf 14465360 14527228))) (.lf 22635598 22635598))) (.spC (.spT (.spC (.spT (.lf 12414021 12414021) (.lf 14409066 14471162)) (.spT (.lf 12356624 12356624) (.lf 14359889 14414959))) (.lf 22523897 22523897)) (.spT (.spC (.spT (.lf 12299917 12299917) (.lf 14301906 14358276)) (.spT (.lf 12243887 12243887) (.lf 14246311 14302680))) (.lf 22415057 22415057))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12188522 12188522) (.lf 14192114 14249100)) (.spT (.lf 12133810 12133810) (.lf 14136838 14193824))) (.lf 22308974 22308974)) (.spT (.spC (.spT (.lf 12079739 12079739) (.lf 14081643 14136869)) (.spT (.lf 12026299 12026299) (.lf 14026690 14088785))) (.lf 22205550 22205550))) (.spC (.spT (.spC (.spT (.lf 11973478 11973478) (.lf 13977781 14034170)) (.spT (.lf 11921265 11921265) (.lf 13930099 13979675))) (.lf 22104690 22104690)) (.spT (.spC (.spT (.lf 11869651 11869651) (.lf 13874693 13928468)) (.spT (.lf 11818625 11818625) (.lf 13827362 13881137))) (.lf 22006306 22006306)))) (.spC (.spC (.spT (.spC (.spT (.lf 11768176 11768176) (.lf 13773508 13827424)) (.spT (.lf 11718295 11718295) (.lf 13713009 13780369))) (.lf 21910313 21910313)) (.spT (.spC (.spT (.lf 11668973 11668973) (.lf 13672991 13728735)) (.spT (.lf 11620200 11620200) (.lf 13632894 13688638))) (.lf 21816628 21816628))) (.spC (.spT (.spC (.spT (.lf 11571967 11571967) (.lf 13577442 13631964)) (.spT (.lf 11524265 11524265) (.lf 13537742 13592264))) (.lf 21725174 21725174)) (.spT (.spC (.spT (.lf 11477086 11477086) (.lf 13477047 13536945)) (.spT (.lf 11430420 11430420) (.lf 13444208 13490971))) (.lf 21635877 21635877)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩) (by decide +kernel) c4_B0a_sub_4_p0 c4_B0a_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩) (by decide +kernel) c4_B0a_sub_4_p2 c4_B0a_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩) (by decide +kernel) c4_B0a_sub_4_p4 c4_B0a_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩) (by decide +kernel) c4_B0a_sub_4_p6 c4_B0a_sub_4_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩) (by decide +kernel) c4_B0a_sub_4_p8 c4_B0a_sub_4_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩) (by decide +kernel) c4_B0a_sub_4_p10 c4_B0a_sub_4_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩) (by decide +kernel) c4_B0a_sub_4_p12 c4_B0a_sub_4_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩) (by decide +kernel) c4_B0a_sub_4_p14 c4_B0a_sub_4_p15))))

private theorem c4_B0a_sub_5_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11384259 11384259) (.lf 13396498 13447827)) (.spT (.lf 11338595 11338595) (.lf 13344219 13395548))) (.lf 21548665 21548665)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11293421 11293421) (.lf 13310328 13355336)) (.spT (.lf 11248728 11248728) (.lf 13264922 13309930))) (.lf 21463471 21463471)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11204509 11204509) (.lf 13224423 13275984)) (.spT (.lf 11160756 11160756) (.lf 13172916 13224477))) (.lf 21380230 21380230)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11117462 11117462) (.lf 13134411 13177730)) (.spT (.lf 11074619 11074619) (.lf 13095969 13139288))) (.lf 21298879 21298879)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11032221 11032221) (.lf 13049787 13096767)) (.spT (.lf 10990260 10990260) (.lf 13011630 13058610))) (.lf 21219358 21219358)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p5 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10948731 10948731) (.lf 12967206 13014372)) (.spT (.lf 10907626 10907626) (.lf 12922906 12970072))) (.lf 21141610 21141610)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p6 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10866939 10866939) (.lf 12883544 12927261)) (.spT (.lf 10826663 10826663) (.lf 12845836 12895838))) (.lf 21065581 21065581)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p7 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10786792 10786792) (.lf 12806572 12856402)) (.spT (.lf 10747321 10747321) (.lf 12769126 12812715))) (.lf 20991217 20991217)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p8 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10708243 10708243) (.lf 12732620 12776282)) (.spT (.lf 10669552 10669552) (.lf 12695354 12739016))) (.lf 20918469 20918469)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p9 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10631242 10631242) (.lf 12650292 12700046)) (.spT (.lf 10593309 10593309) (.lf 12613267 12663020))) (.lf 20847287 20847287)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p10 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10555746 10555746) (.lf 12586829 12630833)) (.spT (.lf 10518549 10518549) (.lf 12543933 12587938))) (.lf 20777625 20777625)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p11 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10481711 10481711) (.lf 12507246 12549386)) (.spT (.lf 10445227 10445227) (.lf 12476740 12518880))) (.lf 20709438 20709438)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p12 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10409094 10409094) (.lf 12436292 12480549)) (.spT (.lf 10373304 10373304) (.lf 12399893 12444150))) (.lf 20642683 20642683)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p13 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10337854 10337854) (.lf 12367727 12412110)) (.spT (.lf 10302739 10302739) (.lf 12331564 12375947))) (.lf 20577320 20577320)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p14 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10267954 10267954) (.lf 12297408 12337960)) (.spT (.lf 10233494 10233494) (.lf 12261451 12307996))) (.lf 20513306 20513306)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_5_p15 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10199356 10199356) (.lf 12227571 12276197)) (.spT (.lf 10165533 10165533) (.lf 12203712 12240409))) (.lf 20450606 20450606)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_5 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11384259 11384259) (.lf 13396498 13447827)) (.spT (.lf 11338595 11338595) (.lf 13344219 13395548))) (.lf 21548665 21548665)) (.spT (.spC (.spT (.lf 11293421 11293421) (.lf 13310328 13355336)) (.spT (.lf 11248728 11248728) (.lf 13264922 13309930))) (.lf 21463471 21463471))) (.spC (.spT (.spC (.spT (.lf 11204509 11204509) (.lf 13224423 13275984)) (.spT (.lf 11160756 11160756) (.lf 13172916 13224477))) (.lf 21380230 21380230)) (.spT (.spC (.spT (.lf 11117462 11117462) (.lf 13134411 13177730)) (.spT (.lf 11074619 11074619) (.lf 13095969 13139288))) (.lf 21298879 21298879)))) (.spC (.spC (.spT (.spC (.spT (.lf 11032221 11032221) (.lf 13049787 13096767)) (.spT (.lf 10990260 10990260) (.lf 13011630 13058610))) (.lf 21219358 21219358)) (.spT (.spC (.spT (.lf 10948731 10948731) (.lf 12967206 13014372)) (.spT (.lf 10907626 10907626) (.lf 12922906 12970072))) (.lf 21141610 21141610))) (.spC (.spT (.spC (.spT (.lf 10866939 10866939) (.lf 12883544 12927261)) (.spT (.lf 10826663 10826663) (.lf 12845836 12895838))) (.lf 21065581 21065581)) (.spT (.spC (.spT (.lf 10786792 10786792) (.lf 12806572 12856402)) (.spT (.lf 10747321 10747321) (.lf 12769126 12812715))) (.lf 20991217 20991217))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10708243 10708243) (.lf 12732620 12776282)) (.spT (.lf 10669552 10669552) (.lf 12695354 12739016))) (.lf 20918469 20918469)) (.spT (.spC (.spT (.lf 10631242 10631242) (.lf 12650292 12700046)) (.spT (.lf 10593309 10593309) (.lf 12613267 12663020))) (.lf 20847287 20847287))) (.spC (.spT (.spC (.spT (.lf 10555746 10555746) (.lf 12586829 12630833)) (.spT (.lf 10518549 10518549) (.lf 12543933 12587938))) (.lf 20777625 20777625)) (.spT (.spC (.spT (.lf 10481711 10481711) (.lf 12507246 12549386)) (.spT (.lf 10445227 10445227) (.lf 12476740 12518880))) (.lf 20709438 20709438)))) (.spC (.spC (.spT (.spC (.spT (.lf 10409094 10409094) (.lf 12436292 12480549)) (.spT (.lf 10373304 10373304) (.lf 12399893 12444150))) (.lf 20642683 20642683)) (.spT (.spC (.spT (.lf 10337854 10337854) (.lf 12367727 12412110)) (.spT (.lf 10302739 10302739) (.lf 12331564 12375947))) (.lf 20577320 20577320))) (.spC (.spT (.spC (.spT (.lf 10267954 10267954) (.lf 12297408 12337960)) (.spT (.lf 10233494 10233494) (.lf 12261451 12307996))) (.lf 20513306 20513306)) (.spT (.spC (.spT (.lf 10199356 10199356) (.lf 12227571 12276197)) (.spT (.lf 10165533 10165533) (.lf 12203712 12240409))) (.lf 20450606 20450606)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩) (by decide +kernel) c4_B0a_sub_5_p0 c4_B0a_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩) (by decide +kernel) c4_B0a_sub_5_p2 c4_B0a_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B0a_sub_5_p4 c4_B0a_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B0a_sub_5_p6 c4_B0a_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B0a_sub_5_p8 c4_B0a_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B0a_sub_5_p10 c4_B0a_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B0a_sub_5_p12 c4_B0a_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B0a_sub_5_p14 c4_B0a_sub_5_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13161508 13161508) (.lf 15147432 15217678)) (.spT (.lf 13094751 13094751) (.lf 15088436 15151307))) (.lf 19140670 19248300)) (.spT (.spC (.spT (.lf 13028859 13028859) (.lf 15022297 15083466)) (.spT (.lf 12963815 12963815) (.lf 14963674 15024842))) (.lf 19019585 19117901))) (.spC (.spT (.spC (.spT (.lf 12899602 12899602) (.lf 14889452 14951558)) (.spT (.lf 12836206 12836206) (.lf 14824275 14893623))) (.lf 18889892 18988208)) (.spT (.spC (.spT (.lf 12773610 12773610) (.lf 14766431 14828086)) (.spT (.lf 12711799 12711799) (.lf 14708862 14770517))) (.lf 22868018 22868018)))) (.spC (.spC (.spT (.spC (.spT (.lf 12650759 12650759) (.lf 14650953 14712590)) (.spT (.lf 12590475 12590475) (.lf 14586757 14648394))) (.lf 22750266 22750266)) (.spT (.spC (.spT (.lf 12530933 12530933) (.lf 14521921 14583788)) (.spT (.lf 12472119 12472119) (.lf 14465360 14527228))) (.lf 22635598 22635598))) (.spC (.spT (.spC (.spT (.lf 12414021 12414021) (.lf 14409066 14471162)) (.spT (.lf 12356624 12356624) (.lf 14359889 14414959))) (.lf 22523897 22523897)) (.spT (.spC (.spT (.lf 12299917 12299917) (.lf 14301906 14358276)) (.spT (.lf 12243887 12243887) (.lf 14246311 14302680))) (.lf 22415057 22415057))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12188522 12188522) (.lf 14192114 14249100)) (.spT (.lf 12133810 12133810) (.lf 14136838 14193824))) (.lf 22308974 22308974)) (.spT (.spC (.spT (.lf 12079739 12079739) (.lf 14081643 14136869)) (.spT (.lf 12026299 12026299) (.lf 14026690 14088785))) (.lf 22205550 22205550))) (.spC (.spT (.spC (.spT (.lf 11973478 11973478) (.lf 13977781 14034170)) (.spT (.lf 11921265 11921265) (.lf 13930099 13979675))) (.lf 22104690 22104690)) (.spT (.spC (.spT (.lf 11869651 11869651) (.lf 13874693 13928468)) (.spT (.lf 11818625 11818625) (.lf 13827362 13881137))) (.lf 22006306 22006306)))) (.spC (.spC (.spT (.spC (.spT (.lf 11768176 11768176) (.lf 13773508 13827424)) (.spT (.lf 11718295 11718295) (.lf 13713009 13780369))) (.lf 21910313 21910313)) (.spT (.spC (.spT (.lf 11668973 11668973) (.lf 13672991 13728735)) (.spT (.lf 11620200 11620200) (.lf 13632894 13688638))) (.lf 21816628 21816628))) (.spC (.spT (.spC (.spT (.lf 11571967 11571967) (.lf 13577442 13631964)) (.spT (.lf 11524265 11524265) (.lf 13537742 13592264))) (.lf 21725174 21725174)) (.spT (.spC (.spT (.lf 11477086 11477086) (.lf 13477047 13536945)) (.spT (.lf 11430420 11430420) (.lf 13444208 13490971))) (.lf 21635877 21635877)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11384259 11384259) (.lf 13396498 13447827)) (.spT (.lf 11338595 11338595) (.lf 13344219 13395548))) (.lf 21548665 21548665)) (.spT (.spC (.spT (.lf 11293421 11293421) (.lf 13310328 13355336)) (.spT (.lf 11248728 11248728) (.lf 13264922 13309930))) (.lf 21463471 21463471))) (.spC (.spT (.spC (.spT (.lf 11204509 11204509) (.lf 13224423 13275984)) (.spT (.lf 11160756 11160756) (.lf 13172916 13224477))) (.lf 21380230 21380230)) (.spT (.spC (.spT (.lf 11117462 11117462) (.lf 13134411 13177730)) (.spT (.lf 11074619 11074619) (.lf 13095969 13139288))) (.lf 21298879 21298879)))) (.spC (.spC (.spT (.spC (.spT (.lf 11032221 11032221) (.lf 13049787 13096767)) (.spT (.lf 10990260 10990260) (.lf 13011630 13058610))) (.lf 21219358 21219358)) (.spT (.spC (.spT (.lf 10948731 10948731) (.lf 12967206 13014372)) (.spT (.lf 10907626 10907626) (.lf 12922906 12970072))) (.lf 21141610 21141610))) (.spC (.spT (.spC (.spT (.lf 10866939 10866939) (.lf 12883544 12927261)) (.spT (.lf 10826663 10826663) (.lf 12845836 12895838))) (.lf 21065581 21065581)) (.spT (.spC (.spT (.lf 10786792 10786792) (.lf 12806572 12856402)) (.spT (.lf 10747321 10747321) (.lf 12769126 12812715))) (.lf 20991217 20991217))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10708243 10708243) (.lf 12732620 12776282)) (.spT (.lf 10669552 10669552) (.lf 12695354 12739016))) (.lf 20918469 20918469)) (.spT (.spC (.spT (.lf 10631242 10631242) (.lf 12650292 12700046)) (.spT (.lf 10593309 10593309) (.lf 12613267 12663020))) (.lf 20847287 20847287))) (.spC (.spT (.spC (.spT (.lf 10555746 10555746) (.lf 12586829 12630833)) (.spT (.lf 10518549 10518549) (.lf 12543933 12587938))) (.lf 20777625 20777625)) (.spT (.spC (.spT (.lf 10481711 10481711) (.lf 12507246 12549386)) (.spT (.lf 10445227 10445227) (.lf 12476740 12518880))) (.lf 20709438 20709438)))) (.spC (.spC (.spT (.spC (.spT (.lf 10409094 10409094) (.lf 12436292 12480549)) (.spT (.lf 10373304 10373304) (.lf 12399893 12444150))) (.lf 20642683 20642683)) (.spT (.spC (.spT (.lf 10337854 10337854) (.lf 12367727 12412110)) (.spT (.lf 10302739 10302739) (.lf 12331564 12375947))) (.lf 20577320 20577320))) (.spC (.spT (.spC (.spT (.lf 10267954 10267954) (.lf 12297408 12337960)) (.spT (.lf 10233494 10233494) (.lf 12261451 12307996))) (.lf 20513306 20513306)) (.spT (.spC (.spT (.lf 10199356 10199356) (.lf 12227571 12276197)) (.spT (.lf 10165533 10165533) (.lf 12203712 12240409))) (.lf 20450606 20450606)))))) = true) :=
  ⟨c4_B0a_sub_4, c4_B0a_sub_5⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:29:22.957599+00:00
-- url     : https://prove2.me/submissions/69d84ae9-185e-4d19-b2c0-aebe670e2cd2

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_24_p0 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13923053 27560153) (.lf 17302435 34183742)) (.spT (.lf 13828247 27168040) (.lf 17184617 33880781))) (.spC (.spT (.lf 13747326 26939445) (.lf 17084055 33612904)) (.spT (.lf 13653715 26702368) (.lf 16967724 33330385)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_24_p1 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13442391 26477150) (.lf 16868883 33066557)) (.spT (.lf 13363857 26007229) (.lf 16770330 32820176))) (.spC (.spT (.lf 13285781 25802087) (.lf 16672352 32575230)) (.spT (.lf 13208162 25598147) (.lf 16574948 32331720)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_24_p2 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13132737 25401322) (.lf 16480297 32096443)) (.spT (.lf 13068737 25209072) (.lf 16399984 31871566))) (.spC (.spT (.lf 12992348 25024122) (.lf 16304123 31647672)) (.spT (.lf 12687937 24716483) (.lf 16240559 31441089)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_24_p3 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12614067 24409276) (.lf 16146005 31220872)) (.spT (.lf 12552595 24237892) (.lf 16067321 31016293))) (.spC (.spT (.lf 12491600 24083301) (.lf 15989248 30828765)) (.spT (.lf 12442900 23907006) (.lf 15926912 30626172)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_24_p4 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12374351 23756916) (.lf 15839169 30439066)) (.spT (.lf 12326108 23597714) (.lf 15777418 30253812))) (.spC (.spT (.lf 12266015 23460919) (.lf 15700499 30084567)) (.spT (.lf 11973830 23074049) (.lf 15639289 29916238)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_24_p5 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11938850 22926293) (.lf 15593601 29748493)) (.spT (.lf 11880669 22792357) (.lf 15517608 29581310))) (.spC (.spT (.lf 11822714 22658705) (.lf 15441912 29414541)) (.spT (.lf 11788144 22527953) (.lf 15396760 29264035)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_24_p6 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11753730 22397612) (.lf 15351810 29114028)) (.spT (.lf 11696562 22027303) (.lf 15277142 28949758))) (.spC (.spT (.lf 11650894 22024027) (.lf 15217494 28800567)) (.spT (.lf 11616794 21791705) (.lf 15172955 28666950)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_24_p7 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 11571501 21670617) (.lf 15113797 28519056)) (.spT (.spC (.lf 11526388 21550008) (.lf 11526388 21550008)) (.lf 15054874 28371748))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_24_p8 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 11492751 21452758) (.lf 11492751 21452758)) (.lf 15010940 28254590)) (.spT (.spC (.lf 11347208 21310745) (.lf 11324827 21243601)) (.lf 14967005 28137431))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_24 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13923053 27560153) (.lf 17302435 34183742)) (.spT (.lf 13828247 27168040) (.lf 17184617 33880781))) (.spC (.spT (.lf 13747326 26939445) (.lf 17084055 33612904)) (.spT (.lf 13653715 26702368) (.lf 16967724 33330385)))) (.spC (.spC (.spT (.lf 13442391 26477150) (.lf 16868883 33066557)) (.spT (.lf 13363857 26007229) (.lf 16770330 32820176))) (.spC (.spT (.lf 13285781 25802087) (.lf 16672352 32575230)) (.spT (.lf 13208162 25598147) (.lf 16574948 32331720))))) (.spC (.spC (.spC (.spT (.lf 13132737 25401322) (.lf 16480297 32096443)) (.spT (.lf 13068737 25209072) (.lf 16399984 31871566))) (.spC (.spT (.lf 12992348 25024122) (.lf 16304123 31647672)) (.spT (.lf 12687937 24716483) (.lf 16240559 31441089)))) (.spC (.spC (.spT (.lf 12614067 24409276) (.lf 16146005 31220872)) (.spT (.lf 12552595 24237892) (.lf 16067321 31016293))) (.spC (.spT (.lf 12491600 24083301) (.lf 15989248 30828765)) (.spT (.lf 12442900 23907006) (.lf 15926912 30626172)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12374351 23756916) (.lf 15839169 30439066)) (.spT (.lf 12326108 23597714) (.lf 15777418 30253812))) (.spC (.spT (.lf 12266015 23460919) (.lf 15700499 30084567)) (.spT (.lf 11973830 23074049) (.lf 15639289 29916238)))) (.spC (.spC (.spT (.lf 11938850 22926293) (.lf 15593601 29748493)) (.spT (.lf 11880669 22792357) (.lf 15517608 29581310))) (.spC (.spT (.lf 11822714 22658705) (.lf 15441912 29414541)) (.spT (.lf 11788144 22527953) (.lf 15396760 29264035))))) (.spC (.spC (.spC (.spT (.lf 11753730 22397612) (.lf 15351810 29114028)) (.spT (.lf 11696562 22027303) (.lf 15277142 28949758))) (.spC (.spT (.lf 11650894 22024027) (.lf 15217494 28800567)) (.spT (.lf 11616794 21791705) (.lf 15172955 28666950)))) (.spC (.spC (.spT (.lf 11571501 21670617) (.lf 15113797 28519056)) (.spT (.spC (.lf 11526388 21550008) (.lf 11526388 21550008)) (.lf 15054874 28371748))) (.spC (.spT (.spC (.lf 11492751 21452758) (.lf 11492751 21452758)) (.lf 15010940 28254590)) (.spT (.spC (.lf 11347208 21310745) (.lf 11324827 21243601)) (.lf 14967005 28137431))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B9_sub_24_p0 c4_B9_sub_24_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B9_sub_24_p2 c4_B9_sub_24_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B9_sub_24_p4 c4_B9_sub_24_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B9_sub_24_p6 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) c4_B9_sub_24_p7 c4_B9_sub_24_p8))))

private theorem c4_B9_sub_25_p0 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 11301586 21119581) (.spT (.lf 9415128 17682381) (.lf 11262957 21114063))) (.lf 14913433 27993742)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p1 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9401370 17633378) (.lf 11246499 21060046)) (.spT (.lf 9364574 17569759) (.lf 11202481 20983015))) (.lf 14869784 27870069)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p2 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9349819 17515737) (.lf 11184830 20923615)) (.spT (.lf 9322586 17460508) (.lf 11152252 20858460))) (.lf 14826234 27746723)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p3 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9304378 17405968) (.lf 11130471 20797284)) (.spT (.lf 9281751 17267920) (.lf 11103403 20737734))) (.lf 14782882 27631119)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p4 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9259177 17213829) (.lf 11076399 20675204)) (.spT (.lf 9241128 17155802) (.lf 11054807 20610429))) (.lf 14739743 27516086)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p5 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9218600 17105561) (.lf 11027858 20551766)) (.spT (.lf 9196093 17054743) (.lf 11000934 20492535))) (.lf 14703810 27401100)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p6 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9178209 17008029) (.lf 10979539 20439135)) (.spT (.lf 9070211 16952018) (.lf 10952708 20374739))) (.lf 14653696 27286590)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p7 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9052522 16900448) (.lf 10931347 20316494)) (.spT (.lf 9025923 16771803) (.lf 10899228 20262962))) (.lf 14617955 27179367)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p8 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9010923 16715866) (.lf 10881114 20201223)) (.spT (.lf 8993426 16669813) (.lf 10859986 20148402))) (.lf 14575467 27073395)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p9 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8971480 16623538) (.lf 10833485 20093639)) (.spT (.lf 8954026 16577597) (.lf 10812409 20040947))) (.lf 14539900 26959579)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p10 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8936546 16531602) (.lf 10791301 19988190)) (.spT (.lf 8919143 16480541) (.lf 10770286 19930398))) (.lf 14497385 26860324)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p11 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8902562 16433924) (.lf 10750264 19877368)) (.spT (.lf 8843464 16346776) (.lf 10729511 19825485))) (.lf 14469098 26761317)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p12 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8876624 16344876) (.lf 10718942 19778288)) (.spT (.lf 8850919 16303086) (.lf 10687903 19726555))) (.lf 14426941 26662872)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p13 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8750313 16172418) (.lf 10667048 19672543)) (.spT (.lf 8807995 16203719) (.lf 10636069 19610585))) (.lf 14398790 26564347)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p14 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8716248 16087282) (.lf 10625521 19573781)) (.spT (.lf 8699356 16042559) (.lf 10604929 19522301))) (.lf 14356634 26466000)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_25_p15 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8682382 15999410) (.lf 10584237 19472363)) (.spT (.lf 8665523 15954774) (.lf 10563685 19420983))) (.lf 14328621 26381961)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_25 :
    evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 11301586 21119581) (.spT (.lf 9415128 17682381) (.lf 11262957 21114063))) (.lf 14913433 27993742)) (.spT (.spC (.spT (.lf 9401370 17633378) (.lf 11246499 21060046)) (.spT (.lf 9364574 17569759) (.lf 11202481 20983015))) (.lf 14869784 27870069))) (.spC (.spT (.spC (.spT (.lf 9349819 17515737) (.lf 11184830 20923615)) (.spT (.lf 9322586 17460508) (.lf 11152252 20858460))) (.lf 14826234 27746723)) (.spT (.spC (.spT (.lf 9304378 17405968) (.lf 11130471 20797284)) (.spT (.lf 9281751 17267920) (.lf 11103403 20737734))) (.lf 14782882 27631119)))) (.spC (.spC (.spT (.spC (.spT (.lf 9259177 17213829) (.lf 11076399 20675204)) (.spT (.lf 9241128 17155802) (.lf 11054807 20610429))) (.lf 14739743 27516086)) (.spT (.spC (.spT (.lf 9218600 17105561) (.lf 11027858 20551766)) (.spT (.lf 9196093 17054743) (.lf 11000934 20492535))) (.lf 14703810 27401100))) (.spC (.spT (.spC (.spT (.lf 9178209 17008029) (.lf 10979539 20439135)) (.spT (.lf 9070211 16952018) (.lf 10952708 20374739))) (.lf 14653696 27286590)) (.spT (.spC (.spT (.lf 9052522 16900448) (.lf 10931347 20316494)) (.spT (.lf 9025923 16771803) (.lf 10899228 20262962))) (.lf 14617955 27179367))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9010923 16715866) (.lf 10881114 20201223)) (.spT (.lf 8993426 16669813) (.lf 10859986 20148402))) (.lf 14575467 27073395)) (.spT (.spC (.spT (.lf 8971480 16623538) (.lf 10833485 20093639)) (.spT (.lf 8954026 16577597) (.lf 10812409 20040947))) (.lf 14539900 26959579))) (.spC (.spT (.spC (.spT (.lf 8936546 16531602) (.lf 10791301 19988190)) (.spT (.lf 8919143 16480541) (.lf 10770286 19930398))) (.lf 14497385 26860324)) (.spT (.spC (.spT (.lf 8902562 16433924) (.lf 10750264 19877368)) (.spT (.lf 8843464 16346776) (.lf 10729511 19825485))) (.lf 14469098 26761317)))) (.spC (.spC (.spT (.spC (.spT (.lf 8876624 16344876) (.lf 10718942 19778288)) (.spT (.lf 8850919 16303086) (.lf 10687903 19726555))) (.lf 14426941 26662872)) (.spT (.spC (.spT (.lf 8750313 16172418) (.lf 10667048 19672543)) (.spT (.lf 8807995 16203719) (.lf 10636069 19610585))) (.lf 14398790 26564347))) (.spC (.spT (.spC (.spT (.lf 8716248 16087282) (.lf 10625521 19573781)) (.spT (.lf 8699356 16042559) (.lf 10604929 19522301))) (.lf 14356634 26466000)) (.spT (.spC (.spT (.lf 8682382 15999410) (.lf 10584237 19472363)) (.spT (.lf 8665523 15954774) (.lf 10563685 19420983))) (.lf 14328621 26381961)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) c4_B9_sub_25_p0 c4_B9_sub_25_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) c4_B9_sub_25_p2 c4_B9_sub_25_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) c4_B9_sub_25_p4 c4_B9_sub_25_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B9_sub_25_p6 c4_B9_sub_25_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B9_sub_25_p8 c4_B9_sub_25_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B9_sub_25_p10 c4_B9_sub_25_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B9_sub_25_p12 c4_B9_sub_25_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B9_sub_25_p14 c4_B9_sub_25_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13923053 27560153) (.lf 17302435 34183742)) (.spT (.lf 13828247 27168040) (.lf 17184617 33880781))) (.spC (.spT (.lf 13747326 26939445) (.lf 17084055 33612904)) (.spT (.lf 13653715 26702368) (.lf 16967724 33330385)))) (.spC (.spC (.spT (.lf 13442391 26477150) (.lf 16868883 33066557)) (.spT (.lf 13363857 26007229) (.lf 16770330 32820176))) (.spC (.spT (.lf 13285781 25802087) (.lf 16672352 32575230)) (.spT (.lf 13208162 25598147) (.lf 16574948 32331720))))) (.spC (.spC (.spC (.spT (.lf 13132737 25401322) (.lf 16480297 32096443)) (.spT (.lf 13068737 25209072) (.lf 16399984 31871566))) (.spC (.spT (.lf 12992348 25024122) (.lf 16304123 31647672)) (.spT (.lf 12687937 24716483) (.lf 16240559 31441089)))) (.spC (.spC (.spT (.lf 12614067 24409276) (.lf 16146005 31220872)) (.spT (.lf 12552595 24237892) (.lf 16067321 31016293))) (.spC (.spT (.lf 12491600 24083301) (.lf 15989248 30828765)) (.spT (.lf 12442900 23907006) (.lf 15926912 30626172)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12374351 23756916) (.lf 15839169 30439066)) (.spT (.lf 12326108 23597714) (.lf 15777418 30253812))) (.spC (.spT (.lf 12266015 23460919) (.lf 15700499 30084567)) (.spT (.lf 11973830 23074049) (.lf 15639289 29916238)))) (.spC (.spC (.spT (.lf 11938850 22926293) (.lf 15593601 29748493)) (.spT (.lf 11880669 22792357) (.lf 15517608 29581310))) (.spC (.spT (.lf 11822714 22658705) (.lf 15441912 29414541)) (.spT (.lf 11788144 22527953) (.lf 15396760 29264035))))) (.spC (.spC (.spC (.spT (.lf 11753730 22397612) (.lf 15351810 29114028)) (.spT (.lf 11696562 22027303) (.lf 15277142 28949758))) (.spC (.spT (.lf 11650894 22024027) (.lf 15217494 28800567)) (.spT (.lf 11616794 21791705) (.lf 15172955 28666950)))) (.spC (.spC (.spT (.lf 11571501 21670617) (.lf 15113797 28519056)) (.spT (.spC (.lf 11526388 21550008) (.lf 11526388 21550008)) (.lf 15054874 28371748))) (.spC (.spT (.spC (.lf 11492751 21452758) (.lf 11492751 21452758)) (.lf 15010940 28254590)) (.spT (.spC (.lf 11347208 21310745) (.lf 11324827 21243601)) (.lf 14967005 28137431))))))) = true) ∧
    (evalC4Tree fn4_B9_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 11301586 21119581) (.spT (.lf 9415128 17682381) (.lf 11262957 21114063))) (.lf 14913433 27993742)) (.spT (.spC (.spT (.lf 9401370 17633378) (.lf 11246499 21060046)) (.spT (.lf 9364574 17569759) (.lf 11202481 20983015))) (.lf 14869784 27870069))) (.spC (.spT (.spC (.spT (.lf 9349819 17515737) (.lf 11184830 20923615)) (.spT (.lf 9322586 17460508) (.lf 11152252 20858460))) (.lf 14826234 27746723)) (.spT (.spC (.spT (.lf 9304378 17405968) (.lf 11130471 20797284)) (.spT (.lf 9281751 17267920) (.lf 11103403 20737734))) (.lf 14782882 27631119)))) (.spC (.spC (.spT (.spC (.spT (.lf 9259177 17213829) (.lf 11076399 20675204)) (.spT (.lf 9241128 17155802) (.lf 11054807 20610429))) (.lf 14739743 27516086)) (.spT (.spC (.spT (.lf 9218600 17105561) (.lf 11027858 20551766)) (.spT (.lf 9196093 17054743) (.lf 11000934 20492535))) (.lf 14703810 27401100))) (.spC (.spT (.spC (.spT (.lf 9178209 17008029) (.lf 10979539 20439135)) (.spT (.lf 9070211 16952018) (.lf 10952708 20374739))) (.lf 14653696 27286590)) (.spT (.spC (.spT (.lf 9052522 16900448) (.lf 10931347 20316494)) (.spT (.lf 9025923 16771803) (.lf 10899228 20262962))) (.lf 14617955 27179367))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9010923 16715866) (.lf 10881114 20201223)) (.spT (.lf 8993426 16669813) (.lf 10859986 20148402))) (.lf 14575467 27073395)) (.spT (.spC (.spT (.lf 8971480 16623538) (.lf 10833485 20093639)) (.spT (.lf 8954026 16577597) (.lf 10812409 20040947))) (.lf 14539900 26959579))) (.spC (.spT (.spC (.spT (.lf 8936546 16531602) (.lf 10791301 19988190)) (.spT (.lf 8919143 16480541) (.lf 10770286 19930398))) (.lf 14497385 26860324)) (.spT (.spC (.spT (.lf 8902562 16433924) (.lf 10750264 19877368)) (.spT (.lf 8843464 16346776) (.lf 10729511 19825485))) (.lf 14469098 26761317)))) (.spC (.spC (.spT (.spC (.spT (.lf 8876624 16344876) (.lf 10718942 19778288)) (.spT (.lf 8850919 16303086) (.lf 10687903 19726555))) (.lf 14426941 26662872)) (.spT (.spC (.spT (.lf 8750313 16172418) (.lf 10667048 19672543)) (.spT (.lf 8807995 16203719) (.lf 10636069 19610585))) (.lf 14398790 26564347))) (.spC (.spT (.spC (.spT (.lf 8716248 16087282) (.lf 10625521 19573781)) (.spT (.lf 8699356 16042559) (.lf 10604929 19522301))) (.lf 14356634 26466000)) (.spT (.spC (.spT (.lf 8682382 15999410) (.lf 10584237 19472363)) (.spT (.lf 8665523 15954774) (.lf 10563685 19420983))) (.lf 14328621 26381961)))))) = true) :=
  ⟨c4_B9_sub_24, c4_B9_sub_25⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P00_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:28.122371+00:00
-- url     : https://prove2.me/submissions/c3b05615-8ca7-45ee-a12d-8c5b9ffc172e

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

private theorem c4_B0a_sub_19_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13403327 13403327) (.lf 15474304 15533577)) (.spT (.lf 13340451 13340451) (.lf 15414093 15473365))) (.lf 23897780 23897780)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_19_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13278359 13278359) (.lf 15353970 15412798)) (.spT (.lf 13217035 13217035) (.lf 15294110 15360421))) (.lf 23785336 23785336)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_19_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13156466 13156466) (.lf 15241136 15292829)) (.spT (.lf 13096637 13096637) (.lf 15174354 15233468))) (.lf 23675910 23675910)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_19_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13037536 13037536) (.lf 15114307 15181063)) (.spT (.lf 12979149 12979149) (.lf 15062798 15122195))) (.lf 23569390 23569390)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_19_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12921462 12921462) (.lf 15004421 15061948)) (.spT (.lf 12864465 12864465) (.lf 14945867 15003394))) (.lf 23465670 23465670)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_19_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12808143 12808143) (.lf 14900034 14951574)) (.spT (.lf 12752486 12752486) (.lf 14842085 14900869))) (.lf 23295920 23428195)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_19_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12697481 12697481) (.lf 14791464 14852394)) (.spT (.lf 12643117 12643117) (.lf 14733853 14794784))) (.spC (.lf 23197005 23301144) (.lf 23197005 23301144))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_19_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12589383 12589383) (.lf 14683549 14740531)) (.spT (.lf 12536268 12536268) (.lf 14633386 14690368))) (.spC (.lf 23083960 23243357) (.lf 23083960 23243357))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_19 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13403327 13403327) (.lf 15474304 15533577)) (.spT (.lf 13340451 13340451) (.lf 15414093 15473365))) (.lf 23897780 23897780)) (.spT (.spC (.spT (.lf 13278359 13278359) (.lf 15353970 15412798)) (.spT (.lf 13217035 13217035) (.lf 15294110 15360421))) (.lf 23785336 23785336))) (.spC (.spT (.spC (.spT (.lf 13156466 13156466) (.lf 15241136 15292829)) (.spT (.lf 13096637 13096637) (.lf 15174354 15233468))) (.lf 23675910 23675910)) (.spT (.spC (.spT (.lf 13037536 13037536) (.lf 15114307 15181063)) (.spT (.lf 12979149 12979149) (.lf 15062798 15122195))) (.lf 23569390 23569390)))) (.spC (.spC (.spT (.spC (.spT (.lf 12921462 12921462) (.lf 15004421 15061948)) (.spT (.lf 12864465 12864465) (.lf 14945867 15003394))) (.lf 23465670 23465670)) (.spT (.spC (.spT (.lf 12808143 12808143) (.lf 14900034 14951574)) (.spT (.lf 12752486 12752486) (.lf 14842085 14900869))) (.lf 23295920 23428195))) (.spC (.spT (.spC (.spT (.lf 12697481 12697481) (.lf 14791464 14852394)) (.spT (.lf 12643117 12643117) (.lf 14733853 14794784))) (.spC (.lf 23197005 23301144) (.lf 23197005 23301144))) (.spT (.spC (.spT (.lf 12589383 12589383) (.lf 14683549 14740531)) (.spT (.lf 12536268 12536268) (.lf 14633386 14690368))) (.spC (.lf 23083960 23243357) (.lf 23083960 23243357)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩) (by decide +kernel) c4_B0a_sub_19_p0 c4_B0a_sub_19_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩) (by decide +kernel) c4_B0a_sub_19_p2 c4_B0a_sub_19_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩) (by decide +kernel) c4_B0a_sub_19_p4 c4_B0a_sub_19_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩) (by decide +kernel) c4_B0a_sub_19_p6 c4_B0a_sub_19_p7)))

private theorem c4_B0a_sub_20_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12483762 12483762) (.lf 14583028 14636095)) (.spT (.lf 12431853 12431853) (.lf 14526174 14579241))) (.spC (.lf 23023399 23127341) (.lf 23023399 23127341))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_20_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12380532 12380532) (.lf 14482523 14532864)) (.spT (.lf 12329789 12329789) (.lf 14433095 14483435))) (.spC (.lf 22933639 23092323) (.lf 22963254 22963254))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_20_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12279614 12279614) (.lf 14380974 14438670)) (.spT (.lf 12229998 12229998) (.lf 16487966 16487966))) (.spC (.lf 22810579 22896226) (.spT (.lf 20745933 20745933) (.lf 22810579 22940778)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_20_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12180931 12180931) (.lf 16441185 16441185)) (.spT (.lf 12132404 12132404) (.lf 16394941 16394941))) (.spC (.spT (.lf 20701438 20701438) (.lf 22766082 22907641)) (.spT (.lf 20657477 20657477) (.lf 22721747 22852222)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_20_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12084409 12084409) (.lf 16349224 16349224)) (.spT (.lf 12036936 12036936) (.lf 16304028 16304028))) (.spC (.spT (.lf 20614040 20614040) (.lf 22683123 22818604)) (.spT (.lf 20571119 20571119) (.lf 22627772 22763252)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_20_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11989978 11989978) (.lf 16259342 16259342)) (.spT (.lf 11943525 11943525) (.lf 16215158 16215158))) (.spC (.spT (.lf 20528705 20528705) (.lf 22605739 22729960)) (.spT (.lf 20486791 20486791) (.lf 22561673 22685895)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_20_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11897570 11897570) (.lf 16171469 16171469)) (.spT (.lf 11822385 11872394) (.lf 16128266 16128266))) (.spC (.spT (.lf 20445367 20445367) (.lf 22523148 22652785)) (.spT (.lf 20404427 20404427) (.lf 22479158 22608795)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_20_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 11774165 11824347) (.lf 11774165 11824347)) (.lf 16085541 16085541)) (.spT (.spC (.lf 11733980 11784162) (.lf 11751558 11751558)) (.lf 16043288 16043288))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_20_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20363961 20363961) (.lf 22435274 22556385)) (.spT (.lf 20323964 20323964) (.lf 22402442 22523553))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_20 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12483762 12483762) (.lf 14583028 14636095)) (.spT (.lf 12431853 12431853) (.lf 14526174 14579241))) (.spC (.lf 23023399 23127341) (.lf 23023399 23127341))) (.spT (.spC (.spT (.lf 12380532 12380532) (.lf 14482523 14532864)) (.spT (.lf 12329789 12329789) (.lf 14433095 14483435))) (.spC (.lf 22933639 23092323) (.lf 22963254 22963254)))) (.spC (.spT (.spC (.spT (.lf 12279614 12279614) (.lf 14380974 14438670)) (.spT (.lf 12229998 12229998) (.lf 16487966 16487966))) (.spC (.lf 22810579 22896226) (.spT (.lf 20745933 20745933) (.lf 22810579 22940778)))) (.spT (.spC (.spT (.lf 12180931 12180931) (.lf 16441185 16441185)) (.spT (.lf 12132404 12132404) (.lf 16394941 16394941))) (.spC (.spT (.lf 20701438 20701438) (.lf 22766082 22907641)) (.spT (.lf 20657477 20657477) (.lf 22721747 22852222)))))) (.spC (.spC (.spT (.spC (.spT (.lf 12084409 12084409) (.lf 16349224 16349224)) (.spT (.lf 12036936 12036936) (.lf 16304028 16304028))) (.spC (.spT (.lf 20614040 20614040) (.lf 22683123 22818604)) (.spT (.lf 20571119 20571119) (.lf 22627772 22763252)))) (.spT (.spC (.spT (.lf 11989978 11989978) (.lf 16259342 16259342)) (.spT (.lf 11943525 11943525) (.lf 16215158 16215158))) (.spC (.spT (.lf 20528705 20528705) (.lf 22605739 22729960)) (.spT (.lf 20486791 20486791) (.lf 22561673 22685895))))) (.spC (.spT (.spC (.spT (.lf 11897570 11897570) (.lf 16171469 16171469)) (.spT (.lf 11822385 11872394) (.lf 16128266 16128266))) (.spC (.spT (.lf 20445367 20445367) (.lf 22523148 22652785)) (.spT (.lf 20404427 20404427) (.lf 22479158 22608795)))) (.spT (.spC (.spT (.spC (.lf 11774165 11824347) (.lf 11774165 11824347)) (.lf 16085541 16085541)) (.spT (.spC (.lf 11733980 11784162) (.lf 11751558 11751558)) (.lf 16043288 16043288))) (.spC (.spT (.lf 20363961 20363961) (.lf 22435274 22556385)) (.spT (.lf 20323964 20323964) (.lf 22402442 22523553))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B0a_sub_20_p0 c4_B0a_sub_20_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B0a_sub_20_p2 c4_B0a_sub_20_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B0a_sub_20_p4 c4_B0a_sub_20_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B0a_sub_20_p6 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0a_sub_20_p7 c4_B0a_sub_20_p8))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13403327 13403327) (.lf 15474304 15533577)) (.spT (.lf 13340451 13340451) (.lf 15414093 15473365))) (.lf 23897780 23897780)) (.spT (.spC (.spT (.lf 13278359 13278359) (.lf 15353970 15412798)) (.spT (.lf 13217035 13217035) (.lf 15294110 15360421))) (.lf 23785336 23785336))) (.spC (.spT (.spC (.spT (.lf 13156466 13156466) (.lf 15241136 15292829)) (.spT (.lf 13096637 13096637) (.lf 15174354 15233468))) (.lf 23675910 23675910)) (.spT (.spC (.spT (.lf 13037536 13037536) (.lf 15114307 15181063)) (.spT (.lf 12979149 12979149) (.lf 15062798 15122195))) (.lf 23569390 23569390)))) (.spC (.spC (.spT (.spC (.spT (.lf 12921462 12921462) (.lf 15004421 15061948)) (.spT (.lf 12864465 12864465) (.lf 14945867 15003394))) (.lf 23465670 23465670)) (.spT (.spC (.spT (.lf 12808143 12808143) (.lf 14900034 14951574)) (.spT (.lf 12752486 12752486) (.lf 14842085 14900869))) (.lf 23295920 23428195))) (.spC (.spT (.spC (.spT (.lf 12697481 12697481) (.lf 14791464 14852394)) (.spT (.lf 12643117 12643117) (.lf 14733853 14794784))) (.spC (.lf 23197005 23301144) (.lf 23197005 23301144))) (.spT (.spC (.spT (.lf 12589383 12589383) (.lf 14683549 14740531)) (.spT (.lf 12536268 12536268) (.lf 14633386 14690368))) (.spC (.lf 23083960 23243357) (.lf 23083960 23243357)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12483762 12483762) (.lf 14583028 14636095)) (.spT (.lf 12431853 12431853) (.lf 14526174 14579241))) (.spC (.lf 23023399 23127341) (.lf 23023399 23127341))) (.spT (.spC (.spT (.lf 12380532 12380532) (.lf 14482523 14532864)) (.spT (.lf 12329789 12329789) (.lf 14433095 14483435))) (.spC (.lf 22933639 23092323) (.lf 22963254 22963254)))) (.spC (.spT (.spC (.spT (.lf 12279614 12279614) (.lf 14380974 14438670)) (.spT (.lf 12229998 12229998) (.lf 16487966 16487966))) (.spC (.lf 22810579 22896226) (.spT (.lf 20745933 20745933) (.lf 22810579 22940778)))) (.spT (.spC (.spT (.lf 12180931 12180931) (.lf 16441185 16441185)) (.spT (.lf 12132404 12132404) (.lf 16394941 16394941))) (.spC (.spT (.lf 20701438 20701438) (.lf 22766082 22907641)) (.spT (.lf 20657477 20657477) (.lf 22721747 22852222)))))) (.spC (.spC (.spT (.spC (.spT (.lf 12084409 12084409) (.lf 16349224 16349224)) (.spT (.lf 12036936 12036936) (.lf 16304028 16304028))) (.spC (.spT (.lf 20614040 20614040) (.lf 22683123 22818604)) (.spT (.lf 20571119 20571119) (.lf 22627772 22763252)))) (.spT (.spC (.spT (.lf 11989978 11989978) (.lf 16259342 16259342)) (.spT (.lf 11943525 11943525) (.lf 16215158 16215158))) (.spC (.spT (.lf 20528705 20528705) (.lf 22605739 22729960)) (.spT (.lf 20486791 20486791) (.lf 22561673 22685895))))) (.spC (.spT (.spC (.spT (.lf 11897570 11897570) (.lf 16171469 16171469)) (.spT (.lf 11822385 11872394) (.lf 16128266 16128266))) (.spC (.spT (.lf 20445367 20445367) (.lf 22523148 22652785)) (.spT (.lf 20404427 20404427) (.lf 22479158 22608795)))) (.spT (.spC (.spT (.spC (.lf 11774165 11824347) (.lf 11774165 11824347)) (.lf 16085541 16085541)) (.spT (.spC (.lf 11733980 11784162) (.lf 11751558 11751558)) (.lf 16043288 16043288))) (.spC (.spT (.lf 20363961 20363961) (.lf 22435274 22556385)) (.spT (.lf 20323964 20323964) (.lf 22402442 22523553))))))) = true) :=
  ⟨c4_B0a_sub_19, c4_B0a_sub_20⟩

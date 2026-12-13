-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:09.730054+00:00
-- url     : https://prove2.me/submissions/7f2e13f2-94ab-474d-8be6-085ff3abb924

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

private theorem c4_B2a_sub_20_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36940212 43548909) (.lf 36940212 43548909)) (.spC (.lf 36652739 43153635) (.lf 36652739 43153635))) (.spC (.spC (.lf 36367495 42797080) (.lf 36367495 42797080)) (.spC (.lf 36119857 42478687) (.lf 36119857 42478687)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_20_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35873991 42162668) (.lf 35873991 42162668)) (.spC (.lf 35646941 41848290) (.lf 35646941 41848290))) (.spC (.spC (.lf 35438897 41588122) (.lf 35438897 41588122)) (.spC (.lf 35249200 41329444) (.lf 35249200 41329444)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_20_p2 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35048217 41059479) (.spT (.lf 33648670 33648670) (.lf 35013990 41025252))) (.spC (.spT (.lf 33544165 33544165) (.lf 34928623 40905658)) (.spT (.lf 33442671 33442671) (.lf 34843390 40786332)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_20_p3 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33344076 33344076) (.lf 34758735 40684878)) (.spT (.lf 33248274 33248274) (.lf 34690880 40583096))) (.spC (.spT (.lf 33155164 33155164) (.lf 34606392 40481677)) (.spT (.lf 33064648 33064648) (.lf 34538867 40380390)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_20_p4 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32976636 32976636) (.lf 34471465 40296497)) (.spT (.lf 32891039 32891039) (.lf 34404203 40178789))) (.spC (.spT (.lf 32807774 32807774) (.lf 34337073 40111659)) (.spT (.lf 32726761 32726761) (.lf 34270074 40011160)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_20_p5 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32647924 32647924) (.lf 34203204 39944356)) (.spT (.lf 32571189 32571189) (.lf 34136466 39844249))) (.spC (.spT (.lf 32496487 32496487) (.lf 34069859 39744337)) (.spT (.lf 32423751 32423751) (.lf 34020000 39677859)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_20 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36940212 43548909) (.lf 36940212 43548909)) (.spC (.lf 36652739 43153635) (.lf 36652739 43153635))) (.spC (.spC (.lf 36367495 42797080) (.lf 36367495 42797080)) (.spC (.lf 36119857 42478687) (.lf 36119857 42478687)))) (.spC (.spC (.spC (.lf 35873991 42162668) (.lf 35873991 42162668)) (.spC (.lf 35646941 41848290) (.lf 35646941 41848290))) (.spC (.spC (.lf 35438897 41588122) (.lf 35438897 41588122)) (.spC (.lf 35249200 41329444) (.lf 35249200 41329444))))) (.spC (.spC (.spC (.spC (.lf 35048217 41059479) (.spT (.lf 33648670 33648670) (.lf 35013990 41025252))) (.spC (.spT (.lf 33544165 33544165) (.lf 34928623 40905658)) (.spT (.lf 33442671 33442671) (.lf 34843390 40786332)))) (.spC (.spC (.spT (.lf 33344076 33344076) (.lf 34758735 40684878)) (.spT (.lf 33248274 33248274) (.lf 34690880 40583096))) (.spC (.spT (.lf 33155164 33155164) (.lf 34606392 40481677)) (.spT (.lf 33064648 33064648) (.lf 34538867 40380390))))) (.spC (.spC (.spC (.spT (.lf 32976636 32976636) (.lf 34471465 40296497)) (.spT (.lf 32891039 32891039) (.lf 34404203 40178789))) (.spC (.spT (.lf 32807774 32807774) (.lf 34337073 40111659)) (.spT (.lf 32726761 32726761) (.lf 34270074 40011160)))) (.spC (.spC (.spT (.lf 32647924 32647924) (.lf 34203204 39944356)) (.spT (.lf 32571189 32571189) (.lf 34136466 39844249))) (.spC (.spT (.lf 32496487 32496487) (.lf 34069859 39744337)) (.spT (.lf 32423751 32423751) (.lf 34020000 39677859))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B2a_sub_20_p0 c4_B2a_sub_20_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B2a_sub_20_p2 c4_B2a_sub_20_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B2a_sub_20_p4 c4_B2a_sub_20_p5)))

private theorem c4_B2a_sub_21_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32352917 32352917) (.lf 33971723 39602664)) (.spT (.lf 32283924 32283924) (.lf 33922008 39536378))) (.spC (.spT (.lf 32216713 32216713) (.lf 33855778 39470108)) (.spT (.lf 32151228 32151228) (.lf 33806233 39387533)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_21_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32087415 32087415) (.lf 33756784 39305086)) (.spT (.lf 32025223 32025223) (.lf 33707384 39255686))) (.spC (.spT (.lf 31964601 31964601) (.lf 33658024 39189851)) (.spT (.lf 31905502 31905502) (.lf 33625171 39124145)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_21_p2 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31847880 31847880) (.lf 33575904 39058730)) (.spT (.lf 31791691 31791691) (.lf 33543147 39009595))) (.spC (.spT (.lf 31736894 31736894) (.lf 33494043 38944145)) (.spT (.lf 31683446 31683446) (.lf 33445004 38878759)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_21_p3 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31631309 31631309) (.lf 33412549 38830093)) (.spT (.lf 31580446 31580446) (.lf 33363629 38764866))) (.spC (.spT (.lf 31530819 31530819) (.lf 33331055 38716001)) (.spT (.lf 31482395 31482395) (.lf 33298521 38667201)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_21_p4 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31435139 31435139) (.lf 33266855 38619562)) (.spT (.lf 31389019 31389019) (.lf 33218172 38570879))) (.spC (.spT (.lf 31344003 31344003) (.lf 33185748 38522227)) (.spT (.lf 31300063 31300063) (.lf 33153356 38473639)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_21_p5 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31257168 31257168) (.lf 33120995 38425130)) (.spT (.lf 31215290 31215290) (.lf 33088666 38376636))) (.spC (.spT (.lf 31174402 31174402) (.lf 33072526 38344355)) (.spT (.lf 31134479 31134479) (.lf 33040244 38295932)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_21_p6 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31095494 31095494) (.lf 33008119 38247721)) (.spT (.lf 31057424 31057424) (.lf 32975900 38215502))) (.spC (.spT (.lf 31020245 31020245) (.lf 32959838 38167269)) (.spT (.lf 30983934 30983934) (.lf 32927666 38135097)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_21_p7 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30948469 30948469) (.lf 32911580 38102957)) (.spT (.lf 30913829 30913829) (.lf 32879472 38054793))) (.spC (.spT (.lf 30879993 30879993) (.lf 32847363 38022669)) (.spT (.lf 30846941 30846941) (.lf 32831324 37990591)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_21 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 32352917 32352917) (.lf 33971723 39602664)) (.spT (.lf 32283924 32283924) (.lf 33922008 39536378))) (.spC (.spT (.lf 32216713 32216713) (.lf 33855778 39470108)) (.spT (.lf 32151228 32151228) (.lf 33806233 39387533)))) (.spC (.spC (.spT (.lf 32087415 32087415) (.lf 33756784 39305086)) (.spT (.lf 32025223 32025223) (.lf 33707384 39255686))) (.spC (.spT (.lf 31964601 31964601) (.lf 33658024 39189851)) (.spT (.lf 31905502 31905502) (.lf 33625171 39124145))))) (.spC (.spC (.spC (.spT (.lf 31847880 31847880) (.lf 33575904 39058730)) (.spT (.lf 31791691 31791691) (.lf 33543147 39009595))) (.spC (.spT (.lf 31736894 31736894) (.lf 33494043 38944145)) (.spT (.lf 31683446 31683446) (.lf 33445004 38878759)))) (.spC (.spC (.spT (.lf 31631309 31631309) (.lf 33412549 38830093)) (.spT (.lf 31580446 31580446) (.lf 33363629 38764866))) (.spC (.spT (.lf 31530819 31530819) (.lf 33331055 38716001)) (.spT (.lf 31482395 31482395) (.lf 33298521 38667201)))))) (.spC (.spC (.spC (.spC (.spT (.lf 31435139 31435139) (.lf 33266855 38619562)) (.spT (.lf 31389019 31389019) (.lf 33218172 38570879))) (.spC (.spT (.lf 31344003 31344003) (.lf 33185748 38522227)) (.spT (.lf 31300063 31300063) (.lf 33153356 38473639)))) (.spC (.spC (.spT (.lf 31257168 31257168) (.lf 33120995 38425130)) (.spT (.lf 31215290 31215290) (.lf 33088666 38376636))) (.spC (.spT (.lf 31174402 31174402) (.lf 33072526 38344355)) (.spT (.lf 31134479 31134479) (.lf 33040244 38295932))))) (.spC (.spC (.spC (.spT (.lf 31095494 31095494) (.lf 33008119 38247721)) (.spT (.lf 31057424 31057424) (.lf 32975900 38215502))) (.spC (.spT (.lf 31020245 31020245) (.lf 32959838 38167269)) (.spT (.lf 30983934 30983934) (.lf 32927666 38135097)))) (.spC (.spC (.spT (.lf 30948469 30948469) (.lf 32911580 38102957)) (.spT (.lf 30913829 30913829) (.lf 32879472 38054793))) (.spC (.spT (.lf 30879993 30879993) (.lf 32847363 38022669)) (.spT (.lf 30846941 30846941) (.lf 32831324 37990591))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B2a_sub_21_p0 c4_B2a_sub_21_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B2a_sub_21_p2 c4_B2a_sub_21_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B2a_sub_21_p4 c4_B2a_sub_21_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B2a_sub_21_p6 c4_B2a_sub_21_p7)))

private theorem c4_B2a_sub_22_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57540446 57540446) (.lf 60530975 71857025)) (.spT (.lf 57242606 57242606) (.lf 60294987 71503043))) (.spC (.spT (.lf 56967876 56967876) (.lf 60060204 71209377)) (.spT (.lf 56714167 56714167) (.lf 59913715 70916401)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_22_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56479629 56479629) (.lf 59709310 70625298)) (.spT (.lf 56262619 56262619) (.lf 59592804 70392286))) (.spC (.spT (.lf 56061672 56061672) (.lf 59418613 70189110)) (.spT (.lf 55875479 55875479) (.lf 59302674 69957232)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_22_p2 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55702864 55702864) (.lf 59188520 69785824)) (.spT (.lf 55542773 55542773) (.lf 59073030 69641462))) (.spC (.spT (.lf 55394253 55394253) (.lf 58957765 69468453)) (.spT (.lf 55256442 55256442) (.lf 58871486 69295893)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_22_p3 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55128563 55128563) (.lf 58785780 69152961)) (.spT (.lf 55009905 55009905) (.lf 58728400 69038201))) (.spC (.spT (.lf 54899825 54899825) (.lf 58642442 68894919)) (.spT (.lf 54797735 54797735) (.lf 58585174 68780383)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_22_p4 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54703098 54703098) (.lf 58533353 68702196)) (.spT (.lf 54615422 54615422) (.lf 58504786 68616496))) (.spC (.spT (.lf 54534257 54534257) (.lf 58447709 68502340)) (.spT (.lf 54459188 54459188) (.lf 58419170 68445262)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_22_p5 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54389834 54389834) (.lf 58390645 68359771)) (.spT (.lf 54325844 54325844) (.lf 58362148 68302776))) (.spC (.spT (.lf 54266894 54266894) (.lf 58333664 68217341)) (.spT (.lf 54212683 54212683) (.lf 58305181 68160374)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_22_p6 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54162934 54162934) (.lf 58305209 68131877)) (.spT (.lf 54117391 54117391) (.lf 58276740 68074938))) (.spC (.spT (.lf 54075813 54075813) (.lf 58276753 68018041)) (.spT (.lf 54037980 54037980) (.lf 58276753 67989586)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_22_p7 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54003685 54003685) (.lf 58276753 67961130)) (.spT (.lf 53972735 53972735) (.lf 58276753 67932675))) (.spC (.spT (.lf 53944951 53944951) (.lf 58276753 67904219)) (.spT (.lf 53920165 53920165) (.lf 58276753 67875764)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_22 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 57540446 57540446) (.lf 60530975 71857025)) (.spT (.lf 57242606 57242606) (.lf 60294987 71503043))) (.spC (.spT (.lf 56967876 56967876) (.lf 60060204 71209377)) (.spT (.lf 56714167 56714167) (.lf 59913715 70916401)))) (.spC (.spC (.spT (.lf 56479629 56479629) (.lf 59709310 70625298)) (.spT (.lf 56262619 56262619) (.lf 59592804 70392286))) (.spC (.spT (.lf 56061672 56061672) (.lf 59418613 70189110)) (.spT (.lf 55875479 55875479) (.lf 59302674 69957232))))) (.spC (.spC (.spC (.spT (.lf 55702864 55702864) (.lf 59188520 69785824)) (.spT (.lf 55542773 55542773) (.lf 59073030 69641462))) (.spC (.spT (.lf 55394253 55394253) (.lf 58957765 69468453)) (.spT (.lf 55256442 55256442) (.lf 58871486 69295893)))) (.spC (.spC (.spT (.lf 55128563 55128563) (.lf 58785780 69152961)) (.spT (.lf 55009905 55009905) (.lf 58728400 69038201))) (.spC (.spT (.lf 54899825 54899825) (.lf 58642442 68894919)) (.spT (.lf 54797735 54797735) (.lf 58585174 68780383)))))) (.spC (.spC (.spC (.spC (.spT (.lf 54703098 54703098) (.lf 58533353 68702196)) (.spT (.lf 54615422 54615422) (.lf 58504786 68616496))) (.spC (.spT (.lf 54534257 54534257) (.lf 58447709 68502340)) (.spT (.lf 54459188 54459188) (.lf 58419170 68445262)))) (.spC (.spC (.spT (.lf 54389834 54389834) (.lf 58390645 68359771)) (.spT (.lf 54325844 54325844) (.lf 58362148 68302776))) (.spC (.spT (.lf 54266894 54266894) (.lf 58333664 68217341)) (.spT (.lf 54212683 54212683) (.lf 58305181 68160374))))) (.spC (.spC (.spC (.spT (.lf 54162934 54162934) (.lf 58305209 68131877)) (.spT (.lf 54117391 54117391) (.lf 58276740 68074938))) (.spC (.spT (.lf 54075813 54075813) (.lf 58276753 68018041)) (.spT (.lf 54037980 54037980) (.lf 58276753 67989586)))) (.spC (.spC (.spT (.lf 54003685 54003685) (.lf 58276753 67961130)) (.spT (.lf 53972735 53972735) (.lf 58276753 67932675))) (.spC (.spT (.lf 53944951 53944951) (.lf 58276753 67904219)) (.spT (.lf 53920165 53920165) (.lf 58276753 67875764))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B2a_sub_22_p0 c4_B2a_sub_22_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B2a_sub_22_p2 c4_B2a_sub_22_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B2a_sub_22_p4 c4_B2a_sub_22_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B2a_sub_22_p6 c4_B2a_sub_22_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36940212 43548909) (.lf 36940212 43548909)) (.spC (.lf 36652739 43153635) (.lf 36652739 43153635))) (.spC (.spC (.lf 36367495 42797080) (.lf 36367495 42797080)) (.spC (.lf 36119857 42478687) (.lf 36119857 42478687)))) (.spC (.spC (.spC (.lf 35873991 42162668) (.lf 35873991 42162668)) (.spC (.lf 35646941 41848290) (.lf 35646941 41848290))) (.spC (.spC (.lf 35438897 41588122) (.lf 35438897 41588122)) (.spC (.lf 35249200 41329444) (.lf 35249200 41329444))))) (.spC (.spC (.spC (.spC (.lf 35048217 41059479) (.spT (.lf 33648670 33648670) (.lf 35013990 41025252))) (.spC (.spT (.lf 33544165 33544165) (.lf 34928623 40905658)) (.spT (.lf 33442671 33442671) (.lf 34843390 40786332)))) (.spC (.spC (.spT (.lf 33344076 33344076) (.lf 34758735 40684878)) (.spT (.lf 33248274 33248274) (.lf 34690880 40583096))) (.spC (.spT (.lf 33155164 33155164) (.lf 34606392 40481677)) (.spT (.lf 33064648 33064648) (.lf 34538867 40380390))))) (.spC (.spC (.spC (.spT (.lf 32976636 32976636) (.lf 34471465 40296497)) (.spT (.lf 32891039 32891039) (.lf 34404203 40178789))) (.spC (.spT (.lf 32807774 32807774) (.lf 34337073 40111659)) (.spT (.lf 32726761 32726761) (.lf 34270074 40011160)))) (.spC (.spC (.spT (.lf 32647924 32647924) (.lf 34203204 39944356)) (.spT (.lf 32571189 32571189) (.lf 34136466 39844249))) (.spC (.spT (.lf 32496487 32496487) (.lf 34069859 39744337)) (.spT (.lf 32423751 32423751) (.lf 34020000 39677859))))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 32352917 32352917) (.lf 33971723 39602664)) (.spT (.lf 32283924 32283924) (.lf 33922008 39536378))) (.spC (.spT (.lf 32216713 32216713) (.lf 33855778 39470108)) (.spT (.lf 32151228 32151228) (.lf 33806233 39387533)))) (.spC (.spC (.spT (.lf 32087415 32087415) (.lf 33756784 39305086)) (.spT (.lf 32025223 32025223) (.lf 33707384 39255686))) (.spC (.spT (.lf 31964601 31964601) (.lf 33658024 39189851)) (.spT (.lf 31905502 31905502) (.lf 33625171 39124145))))) (.spC (.spC (.spC (.spT (.lf 31847880 31847880) (.lf 33575904 39058730)) (.spT (.lf 31791691 31791691) (.lf 33543147 39009595))) (.spC (.spT (.lf 31736894 31736894) (.lf 33494043 38944145)) (.spT (.lf 31683446 31683446) (.lf 33445004 38878759)))) (.spC (.spC (.spT (.lf 31631309 31631309) (.lf 33412549 38830093)) (.spT (.lf 31580446 31580446) (.lf 33363629 38764866))) (.spC (.spT (.lf 31530819 31530819) (.lf 33331055 38716001)) (.spT (.lf 31482395 31482395) (.lf 33298521 38667201)))))) (.spC (.spC (.spC (.spC (.spT (.lf 31435139 31435139) (.lf 33266855 38619562)) (.spT (.lf 31389019 31389019) (.lf 33218172 38570879))) (.spC (.spT (.lf 31344003 31344003) (.lf 33185748 38522227)) (.spT (.lf 31300063 31300063) (.lf 33153356 38473639)))) (.spC (.spC (.spT (.lf 31257168 31257168) (.lf 33120995 38425130)) (.spT (.lf 31215290 31215290) (.lf 33088666 38376636))) (.spC (.spT (.lf 31174402 31174402) (.lf 33072526 38344355)) (.spT (.lf 31134479 31134479) (.lf 33040244 38295932))))) (.spC (.spC (.spC (.spT (.lf 31095494 31095494) (.lf 33008119 38247721)) (.spT (.lf 31057424 31057424) (.lf 32975900 38215502))) (.spC (.spT (.lf 31020245 31020245) (.lf 32959838 38167269)) (.spT (.lf 30983934 30983934) (.lf 32927666 38135097)))) (.spC (.spC (.spT (.lf 30948469 30948469) (.lf 32911580 38102957)) (.spT (.lf 30913829 30913829) (.lf 32879472 38054793))) (.spC (.spT (.lf 30879993 30879993) (.lf 32847363 38022669)) (.spT (.lf 30846941 30846941) (.lf 32831324 37990591))))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 57540446 57540446) (.lf 60530975 71857025)) (.spT (.lf 57242606 57242606) (.lf 60294987 71503043))) (.spC (.spT (.lf 56967876 56967876) (.lf 60060204 71209377)) (.spT (.lf 56714167 56714167) (.lf 59913715 70916401)))) (.spC (.spC (.spT (.lf 56479629 56479629) (.lf 59709310 70625298)) (.spT (.lf 56262619 56262619) (.lf 59592804 70392286))) (.spC (.spT (.lf 56061672 56061672) (.lf 59418613 70189110)) (.spT (.lf 55875479 55875479) (.lf 59302674 69957232))))) (.spC (.spC (.spC (.spT (.lf 55702864 55702864) (.lf 59188520 69785824)) (.spT (.lf 55542773 55542773) (.lf 59073030 69641462))) (.spC (.spT (.lf 55394253 55394253) (.lf 58957765 69468453)) (.spT (.lf 55256442 55256442) (.lf 58871486 69295893)))) (.spC (.spC (.spT (.lf 55128563 55128563) (.lf 58785780 69152961)) (.spT (.lf 55009905 55009905) (.lf 58728400 69038201))) (.spC (.spT (.lf 54899825 54899825) (.lf 58642442 68894919)) (.spT (.lf 54797735 54797735) (.lf 58585174 68780383)))))) (.spC (.spC (.spC (.spC (.spT (.lf 54703098 54703098) (.lf 58533353 68702196)) (.spT (.lf 54615422 54615422) (.lf 58504786 68616496))) (.spC (.spT (.lf 54534257 54534257) (.lf 58447709 68502340)) (.spT (.lf 54459188 54459188) (.lf 58419170 68445262)))) (.spC (.spC (.spT (.lf 54389834 54389834) (.lf 58390645 68359771)) (.spT (.lf 54325844 54325844) (.lf 58362148 68302776))) (.spC (.spT (.lf 54266894 54266894) (.lf 58333664 68217341)) (.spT (.lf 54212683 54212683) (.lf 58305181 68160374))))) (.spC (.spC (.spC (.spT (.lf 54162934 54162934) (.lf 58305209 68131877)) (.spT (.lf 54117391 54117391) (.lf 58276740 68074938))) (.spC (.spT (.lf 54075813 54075813) (.lf 58276753 68018041)) (.spT (.lf 54037980 54037980) (.lf 58276753 67989586)))) (.spC (.spC (.spT (.lf 54003685 54003685) (.lf 58276753 67961130)) (.spT (.lf 53972735 53972735) (.lf 58276753 67932675))) (.spC (.spT (.lf 53944951 53944951) (.lf 58276753 67904219)) (.spT (.lf 53920165 53920165) (.lf 58276753 67875764))))))) = true) :=
  ⟨c4_B2a_sub_20, c4_B2a_sub_21, c4_B2a_sub_22⟩

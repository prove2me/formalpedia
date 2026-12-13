-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:48.120575+00:00
-- url     : https://prove2.me/submissions/b0f0e8d7-f4b1-4b86-81f1-194c3e0f665a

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

private theorem c4_B2b_sub_70_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10495939 10495939) (.lf 10927846 12441895)) (.spT (.lf 10482206 10482206) (.lf 10911815 12431208))) (.lf 17036765 17036765)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10468530 10468530) (.lf 10906494 12409188)) (.spT (.lf 10454910 10454910) (.lf 10895823 12398516))) (.lf 17007895 17007895)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22274924 22274924) (.lf 23025817 26255408)) (.spT (.lf 22244840 22244840) (.lf 23003353 26221712))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10441346 10441346) (.lf 10885214 12381714)) (.spT (.lf 10427838 10427838) (.lf 10863912 12371064))) (.lf 16979299 16979299)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10414385 10414385) (.lf 10853302 12348109)) (.spT (.lf 10400987 10400987) (.lf 10842672 12337478))) (.lf 16950973 16950973)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22215070 22215070) (.lf 22980823 26188303)) (.spT (.lf 22185609 22185609) (.lf 22947225 26143506))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10387644 10387644) (.lf 10828873 12321625)) (.spT (.lf 10374356 10374356) (.lf 10818360 12300598))) (.lf 16922916 16922916)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10361121 10361121) (.lf 10812987 12293267)) (.spT (.lf 10347940 10347940) (.lf 10791991 12272271))) (.lf 16895123 16895123)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22156454 22156454) (.lf 22913627 26101371)) (.spT (.lf 22127601 22127601) (.lf 22902461 26079038))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p9 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10334813 10334813) (.lf 10791889 12269471)) (.spT (.lf 10321739 10321739) (.lf 10776173 12248516))) (.lf 16867591 16867591)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p10 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10308718 10308718) (.lf 10760179 12238732)) (.spT (.lf 10295749 10295749) (.lf 10760179 12217839))) (.lf 16840317 16840317)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_70_p11 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22099048 22099048) (.lf 22880062 26048844)) (.spT (.lf 22070790 22070790) (.lf 22846628 26004265))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_70 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10495939 10495939) (.lf 10927846 12441895)) (.spT (.lf 10482206 10482206) (.lf 10911815 12431208))) (.lf 17036765 17036765)) (.spT (.spC (.spT (.lf 10468530 10468530) (.lf 10906494 12409188)) (.spT (.lf 10454910 10454910) (.lf 10895823 12398516))) (.lf 17007895 17007895))) (.spC (.spT (.lf 22274924 22274924) (.lf 23025817 26255408)) (.spT (.lf 22244840 22244840) (.lf 23003353 26221712)))) (.spT (.spC (.spT (.spC (.spT (.lf 10441346 10441346) (.lf 10885214 12381714)) (.spT (.lf 10427838 10427838) (.lf 10863912 12371064))) (.lf 16979299 16979299)) (.spT (.spC (.spT (.lf 10414385 10414385) (.lf 10853302 12348109)) (.spT (.lf 10400987 10400987) (.lf 10842672 12337478))) (.lf 16950973 16950973))) (.spC (.spT (.lf 22215070 22215070) (.lf 22980823 26188303)) (.spT (.lf 22185609 22185609) (.lf 22947225 26143506))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10387644 10387644) (.lf 10828873 12321625)) (.spT (.lf 10374356 10374356) (.lf 10818360 12300598))) (.lf 16922916 16922916)) (.spT (.spC (.spT (.lf 10361121 10361121) (.lf 10812987 12293267)) (.spT (.lf 10347940 10347940) (.lf 10791991 12272271))) (.lf 16895123 16895123))) (.spC (.spT (.lf 22156454 22156454) (.lf 22913627 26101371)) (.spT (.lf 22127601 22127601) (.lf 22902461 26079038)))) (.spT (.spC (.spT (.spC (.spT (.lf 10334813 10334813) (.lf 10791889 12269471)) (.spT (.lf 10321739 10321739) (.lf 10776173 12248516))) (.lf 16867591 16867591)) (.spT (.spC (.spT (.lf 10308718 10308718) (.lf 10760179 12238732)) (.spT (.lf 10295749 10295749) (.lf 10760179 12217839))) (.lf 16840317 16840317))) (.spC (.spT (.lf 22099048 22099048) (.lf 22880062 26048844)) (.spT (.lf 22070790 22070790) (.lf 22846628 26004265)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩) (by decide +kernel) c4_B2b_sub_70_p0 c4_B2b_sub_70_p1) c4_B2b_sub_70_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩) (by decide +kernel) c4_B2b_sub_70_p3 c4_B2b_sub_70_p4) c4_B2b_sub_70_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩) (by decide +kernel) c4_B2b_sub_70_p6 c4_B2b_sub_70_p7) c4_B2b_sub_70_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩) (by decide +kernel) c4_B2b_sub_70_p9 c4_B2b_sub_70_p10) c4_B2b_sub_70_p11)))

private theorem c4_B2b_sub_71_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10282833 10282833) (.lf 10728961 12198666)) (.spT (.lf 10269968 10269968) (.lf 10728961 12188229))) (.lf 16813299 16813299)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10257155 10257155) (.lf 10718340 12171826)) (.spT (.lf 10244393 10244393) (.lf 10707924 12161410))) (.lf 16786534 16786534)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22042824 22042824) (.lf 22824359 25973554)) (.spT (.lf 22015146 22015146) (.lf 22802134 25940217))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10231683 10231683) (.lf 10697501 12144882)) (.spT (.lf 10219023 10219023) (.lf 10681899 12134480))) (.lf 16760017 16760017)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10206414 10206414) (.lf 10670466 12114209)) (.spT (.lf 10193855 10193855) (.lf 10660035 12103778))) (.lf 16733748 16733748)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21987754 21987754) (.lf 22779775 25912081)) (.spT (.lf 21960644 21960644) (.lf 22768690 25889911))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10181345 10181345) (.lf 10656329 12089448)) (.spT (.lf 10168886 10168886) (.lf 10640764 12079072))) (.lf 16707723 16707723)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10156475 10156475) (.lf 10630459 12059035)) (.spT (.lf 10144114 10144114) (.lf 10614925 12048679))) (.lf 16681938 16681938)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21933813 21933813) (.lf 22735353 25846168)) (.spT (.lf 21907258 21907258) (.lf 22713237 25824052))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p9 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10131801 10131801) (.lf 10609696 12038764)) (.spT (.lf 10119537 10119537) (.lf 10594200 12018102))) (.lf 16656392 16656392)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p10 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10107321 10107321) (.lf 10588163 12005600)) (.spT (.lf 10095154 10095154) (.lf 10577802 11990059))) (.lf 16631082 16631082)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_71_p11 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21880976 21880976) (.lf 22708909 25778281)) (.spT (.lf 21854963 21854963) (.lf 22664512 25756083))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_71 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10282833 10282833) (.lf 10728961 12198666)) (.spT (.lf 10269968 10269968) (.lf 10728961 12188229))) (.lf 16813299 16813299)) (.spT (.spC (.spT (.lf 10257155 10257155) (.lf 10718340 12171826)) (.spT (.lf 10244393 10244393) (.lf 10707924 12161410))) (.lf 16786534 16786534))) (.spC (.spT (.lf 22042824 22042824) (.lf 22824359 25973554)) (.spT (.lf 22015146 22015146) (.lf 22802134 25940217)))) (.spT (.spC (.spT (.spC (.spT (.lf 10231683 10231683) (.lf 10697501 12144882)) (.spT (.lf 10219023 10219023) (.lf 10681899 12134480))) (.lf 16760017 16760017)) (.spT (.spC (.spT (.lf 10206414 10206414) (.lf 10670466 12114209)) (.spT (.lf 10193855 10193855) (.lf 10660035 12103778))) (.lf 16733748 16733748))) (.spC (.spT (.lf 21987754 21987754) (.lf 22779775 25912081)) (.spT (.lf 21960644 21960644) (.lf 22768690 25889911))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10181345 10181345) (.lf 10656329 12089448)) (.spT (.lf 10168886 10168886) (.lf 10640764 12079072))) (.lf 16707723 16707723)) (.spT (.spC (.spT (.lf 10156475 10156475) (.lf 10630459 12059035)) (.spT (.lf 10144114 10144114) (.lf 10614925 12048679))) (.lf 16681938 16681938))) (.spC (.spT (.lf 21933813 21933813) (.lf 22735353 25846168)) (.spT (.lf 21907258 21907258) (.lf 22713237 25824052)))) (.spT (.spC (.spT (.spC (.spT (.lf 10131801 10131801) (.lf 10609696 12038764)) (.spT (.lf 10119537 10119537) (.lf 10594200 12018102))) (.lf 16656392 16656392)) (.spT (.spC (.spT (.lf 10107321 10107321) (.lf 10588163 12005600)) (.spT (.lf 10095154 10095154) (.lf 10577802 11990059))) (.lf 16631082 16631082))) (.spC (.spT (.lf 21880976 21880976) (.lf 22708909 25778281)) (.spT (.lf 21854963 21854963) (.lf 22664512 25756083)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩) (by decide +kernel) c4_B2b_sub_71_p0 c4_B2b_sub_71_p1) c4_B2b_sub_71_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩) (by decide +kernel) c4_B2b_sub_71_p3 c4_B2b_sub_71_p4) c4_B2b_sub_71_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) c4_B2b_sub_71_p6 c4_B2b_sub_71_p7) c4_B2b_sub_71_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) c4_B2b_sub_71_p9 c4_B2b_sub_71_p10) c4_B2b_sub_71_p11)))

private theorem c4_B2b_sub_72_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43871843 43871843) (.lf 45981541 52876585)) (.spT (.lf 43718898 43718898) (.lf 45847092 52697319))) (.spT (.lf 43494201 43494201) (.lf 45623796 52429469))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_72_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 43203119 43203119) (.lf 45335313 52096907)) (.spT (.lf 42921383 42921383) (.lf 45026459 51765992))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_72_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42648590 42648590) (.lf 44740308 51501556)) (.spT (.lf 42384364 42384364) (.lf 44435656 51153382))) (.spC (.spT (.lf 42128349 42128349) (.lf 44176047 50893773)) (.spT (.lf 41880207 41880207) (.lf 43917959 50635685)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_72_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41639620 41639620) (.lf 43584036 50260229)) (.spT (.lf 41406288 41406288) (.lf 43329407 50005600))) (.spC (.spT (.lf 41179923 41179923) (.lf 43118575 49794769)) (.spT (.lf 40960257 40960257) (.lf 42866665 49542859)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_72_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40747033 40747033) (.lf 42657412 49333605)) (.spT (.lf 40540007 40540007) (.lf 42428964 49105157))) (.spC (.spT (.lf 40338947 40338947) (.lf 42222293 48898487)) (.spT (.lf 40143635 40143635) (.lf 41996066 48672259)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_72_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39953862 39953862) (.lf 41802741 48478934)) (.spT (.lf 39769428 39769428) (.lf 41599024 48275217))) (.spC (.spT (.lf 39590144 39590144) (.lf 41335380 47971028)) (.spT (.lf 39415831 39415831) (.lf 41154172 47809954)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_72_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39246315 39246315) (.lf 40974788 47631081)) (.spT (.lf 39081434 39081434) (.lf 40775106 47431399))) (.spC (.spT (.lf 38921029 38921029) (.lf 40655627 47331821)) (.spT (.lf 38764953 38764953) (.lf 40477400 47153593)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_72_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38613063 38613063) (.lf 40284226 46958852)) (.spT (.lf 38465221 38465221) (.lf 40146804 46782167))) (.spC (.spT (.lf 38321297 38321297) (.lf 40009650 46605768)) (.spT (.lf 38181167 38181167) (.lf 39892662 46410790)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_72_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38044710 38044710) (.lf 39756855 46236383)) (.spT (.lf 37911813 37911813) (.lf 39659887 46081234))) (.spC (.spT (.lf 37782366 37782366) (.lf 39544045 45907399)) (.spT (.lf 37656263 37656263) (.lf 39428306 45753081)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_72 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43871843 43871843) (.lf 45981541 52876585)) (.spT (.lf 43718898 43718898) (.lf 45847092 52697319))) (.spT (.lf 43494201 43494201) (.lf 45623796 52429469))) (.spC (.spT (.lf 43203119 43203119) (.lf 45335313 52096907)) (.spT (.lf 42921383 42921383) (.lf 45026459 51765992)))) (.spC (.spC (.spT (.lf 42648590 42648590) (.lf 44740308 51501556)) (.spT (.lf 42384364 42384364) (.lf 44435656 51153382))) (.spC (.spT (.lf 42128349 42128349) (.lf 44176047 50893773)) (.spT (.lf 41880207 41880207) (.lf 43917959 50635685))))) (.spC (.spC (.spC (.spT (.lf 41639620 41639620) (.lf 43584036 50260229)) (.spT (.lf 41406288 41406288) (.lf 43329407 50005600))) (.spC (.spT (.lf 41179923 41179923) (.lf 43118575 49794769)) (.spT (.lf 40960257 40960257) (.lf 42866665 49542859)))) (.spC (.spC (.spT (.lf 40747033 40747033) (.lf 42657412 49333605)) (.spT (.lf 40540007 40540007) (.lf 42428964 49105157))) (.spC (.spT (.lf 40338947 40338947) (.lf 42222293 48898487)) (.spT (.lf 40143635 40143635) (.lf 41996066 48672259)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39953862 39953862) (.lf 41802741 48478934)) (.spT (.lf 39769428 39769428) (.lf 41599024 48275217))) (.spC (.spT (.lf 39590144 39590144) (.lf 41335380 47971028)) (.spT (.lf 39415831 39415831) (.lf 41154172 47809954)))) (.spC (.spC (.spT (.lf 39246315 39246315) (.lf 40974788 47631081)) (.spT (.lf 39081434 39081434) (.lf 40775106 47431399))) (.spC (.spT (.lf 38921029 38921029) (.lf 40655627 47331821)) (.spT (.lf 38764953 38764953) (.lf 40477400 47153593))))) (.spC (.spC (.spC (.spT (.lf 38613063 38613063) (.lf 40284226 46958852)) (.spT (.lf 38465221 38465221) (.lf 40146804 46782167))) (.spC (.spT (.lf 38321297 38321297) (.lf 40009650 46605768)) (.spT (.lf 38181167 38181167) (.lf 39892662 46410790)))) (.spC (.spC (.spT (.lf 38044710 38044710) (.lf 39756855 46236383)) (.spT (.lf 37911813 37911813) (.lf 39659887 46081234))) (.spC (.spT (.lf 37782366 37782366) (.lf 39544045 45907399)) (.spT (.lf 37656263 37656263) (.lf 39428306 45753081))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B2b_sub_72_p0 c4_B2b_sub_72_p1) c4_B2b_sub_72_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B2b_sub_72_p3 c4_B2b_sub_72_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B2b_sub_72_p5 c4_B2b_sub_72_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B2b_sub_72_p7 c4_B2b_sub_72_p8)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10495939 10495939) (.lf 10927846 12441895)) (.spT (.lf 10482206 10482206) (.lf 10911815 12431208))) (.lf 17036765 17036765)) (.spT (.spC (.spT (.lf 10468530 10468530) (.lf 10906494 12409188)) (.spT (.lf 10454910 10454910) (.lf 10895823 12398516))) (.lf 17007895 17007895))) (.spC (.spT (.lf 22274924 22274924) (.lf 23025817 26255408)) (.spT (.lf 22244840 22244840) (.lf 23003353 26221712)))) (.spT (.spC (.spT (.spC (.spT (.lf 10441346 10441346) (.lf 10885214 12381714)) (.spT (.lf 10427838 10427838) (.lf 10863912 12371064))) (.lf 16979299 16979299)) (.spT (.spC (.spT (.lf 10414385 10414385) (.lf 10853302 12348109)) (.spT (.lf 10400987 10400987) (.lf 10842672 12337478))) (.lf 16950973 16950973))) (.spC (.spT (.lf 22215070 22215070) (.lf 22980823 26188303)) (.spT (.lf 22185609 22185609) (.lf 22947225 26143506))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10387644 10387644) (.lf 10828873 12321625)) (.spT (.lf 10374356 10374356) (.lf 10818360 12300598))) (.lf 16922916 16922916)) (.spT (.spC (.spT (.lf 10361121 10361121) (.lf 10812987 12293267)) (.spT (.lf 10347940 10347940) (.lf 10791991 12272271))) (.lf 16895123 16895123))) (.spC (.spT (.lf 22156454 22156454) (.lf 22913627 26101371)) (.spT (.lf 22127601 22127601) (.lf 22902461 26079038)))) (.spT (.spC (.spT (.spC (.spT (.lf 10334813 10334813) (.lf 10791889 12269471)) (.spT (.lf 10321739 10321739) (.lf 10776173 12248516))) (.lf 16867591 16867591)) (.spT (.spC (.spT (.lf 10308718 10308718) (.lf 10760179 12238732)) (.spT (.lf 10295749 10295749) (.lf 10760179 12217839))) (.lf 16840317 16840317))) (.spC (.spT (.lf 22099048 22099048) (.lf 22880062 26048844)) (.spT (.lf 22070790 22070790) (.lf 22846628 26004265)))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10282833 10282833) (.lf 10728961 12198666)) (.spT (.lf 10269968 10269968) (.lf 10728961 12188229))) (.lf 16813299 16813299)) (.spT (.spC (.spT (.lf 10257155 10257155) (.lf 10718340 12171826)) (.spT (.lf 10244393 10244393) (.lf 10707924 12161410))) (.lf 16786534 16786534))) (.spC (.spT (.lf 22042824 22042824) (.lf 22824359 25973554)) (.spT (.lf 22015146 22015146) (.lf 22802134 25940217)))) (.spT (.spC (.spT (.spC (.spT (.lf 10231683 10231683) (.lf 10697501 12144882)) (.spT (.lf 10219023 10219023) (.lf 10681899 12134480))) (.lf 16760017 16760017)) (.spT (.spC (.spT (.lf 10206414 10206414) (.lf 10670466 12114209)) (.spT (.lf 10193855 10193855) (.lf 10660035 12103778))) (.lf 16733748 16733748))) (.spC (.spT (.lf 21987754 21987754) (.lf 22779775 25912081)) (.spT (.lf 21960644 21960644) (.lf 22768690 25889911))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10181345 10181345) (.lf 10656329 12089448)) (.spT (.lf 10168886 10168886) (.lf 10640764 12079072))) (.lf 16707723 16707723)) (.spT (.spC (.spT (.lf 10156475 10156475) (.lf 10630459 12059035)) (.spT (.lf 10144114 10144114) (.lf 10614925 12048679))) (.lf 16681938 16681938))) (.spC (.spT (.lf 21933813 21933813) (.lf 22735353 25846168)) (.spT (.lf 21907258 21907258) (.lf 22713237 25824052)))) (.spT (.spC (.spT (.spC (.spT (.lf 10131801 10131801) (.lf 10609696 12038764)) (.spT (.lf 10119537 10119537) (.lf 10594200 12018102))) (.lf 16656392 16656392)) (.spT (.spC (.spT (.lf 10107321 10107321) (.lf 10588163 12005600)) (.spT (.lf 10095154 10095154) (.lf 10577802 11990059))) (.lf 16631082 16631082))) (.spC (.spT (.lf 21880976 21880976) (.lf 22708909 25778281)) (.spT (.lf 21854963 21854963) (.lf 22664512 25756083)))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43871843 43871843) (.lf 45981541 52876585)) (.spT (.lf 43718898 43718898) (.lf 45847092 52697319))) (.spT (.lf 43494201 43494201) (.lf 45623796 52429469))) (.spC (.spT (.lf 43203119 43203119) (.lf 45335313 52096907)) (.spT (.lf 42921383 42921383) (.lf 45026459 51765992)))) (.spC (.spC (.spT (.lf 42648590 42648590) (.lf 44740308 51501556)) (.spT (.lf 42384364 42384364) (.lf 44435656 51153382))) (.spC (.spT (.lf 42128349 42128349) (.lf 44176047 50893773)) (.spT (.lf 41880207 41880207) (.lf 43917959 50635685))))) (.spC (.spC (.spC (.spT (.lf 41639620 41639620) (.lf 43584036 50260229)) (.spT (.lf 41406288 41406288) (.lf 43329407 50005600))) (.spC (.spT (.lf 41179923 41179923) (.lf 43118575 49794769)) (.spT (.lf 40960257 40960257) (.lf 42866665 49542859)))) (.spC (.spC (.spT (.lf 40747033 40747033) (.lf 42657412 49333605)) (.spT (.lf 40540007 40540007) (.lf 42428964 49105157))) (.spC (.spT (.lf 40338947 40338947) (.lf 42222293 48898487)) (.spT (.lf 40143635 40143635) (.lf 41996066 48672259)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39953862 39953862) (.lf 41802741 48478934)) (.spT (.lf 39769428 39769428) (.lf 41599024 48275217))) (.spC (.spT (.lf 39590144 39590144) (.lf 41335380 47971028)) (.spT (.lf 39415831 39415831) (.lf 41154172 47809954)))) (.spC (.spC (.spT (.lf 39246315 39246315) (.lf 40974788 47631081)) (.spT (.lf 39081434 39081434) (.lf 40775106 47431399))) (.spC (.spT (.lf 38921029 38921029) (.lf 40655627 47331821)) (.spT (.lf 38764953 38764953) (.lf 40477400 47153593))))) (.spC (.spC (.spC (.spT (.lf 38613063 38613063) (.lf 40284226 46958852)) (.spT (.lf 38465221 38465221) (.lf 40146804 46782167))) (.spC (.spT (.lf 38321297 38321297) (.lf 40009650 46605768)) (.spT (.lf 38181167 38181167) (.lf 39892662 46410790)))) (.spC (.spC (.spT (.lf 38044710 38044710) (.lf 39756855 46236383)) (.spT (.lf 37911813 37911813) (.lf 39659887 46081234))) (.spC (.spT (.lf 37782366 37782366) (.lf 39544045 45907399)) (.spT (.lf 37656263 37656263) (.lf 39428306 45753081))))))) = true) :=
  ⟨c4_B2b_sub_70, c4_B2b_sub_71, c4_B2b_sub_72⟩

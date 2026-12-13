-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:39:36.516593+00:00
-- url     : https://prove2.me/submissions/bbb7d6e9-b2f3-4bcf-a020-ec136e4b6c91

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_62_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11120689 11120689) (.lf 11301753 13258249)) (.spT (.lf 11104725 11104725) (.lf 11279786 13236283))) (.lf 17783750 17783750)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11088831 11088831) (.lf 11279722 13217009)) (.spT (.lf 11073007 11073007) (.lf 11257798 13206047))) (.lf 17749538 17749538)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23120592 23120592) (.lf 23381275 27477110)) (.spT (.lf 23084441 23084441) (.lf 23335742 27420194))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11057251 11057251) (.lf 11245574 13183861)) (.spT (.lf 11041565 11041565) (.lf 11229173 13167460))) (.lf 17715665 17715665)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11025947 11025947) (.lf 11218153 13151916)) (.spT (.lf 11010397 11010397) (.lf 11196306 13130070))) (.lf 17682126 17682126)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23048677 23048677) (.lf 23316998 27374163)) (.spT (.lf 23013295 23013295) (.lf 23294227 27328622))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10994914 10994914) (.lf 11192027 13113533)) (.spT (.lf 10979499 10979499) (.lf 11175681 13091737))) (.lf 17648916 17648916)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10964150 10964150) (.lf 11164703 13080578)) (.spT (.lf 10948867 10948867) (.lf 11153832 13058835))) (.lf 17616033 17616033)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p8 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22978291 22978291) (.lf 23260105 27296722)) (.spT (.lf 22943658 22943658) (.lf 23226049 27251314))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p9 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10933650 10933650) (.lf 11132105 13040324)) (.spT (.lf 10918499 10918499) (.lf 11121255 13024049))) (.lf 17583471 17583471)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p10 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10903412 10903412) (.lf 11110342 13006127)) (.spT (.lf 10888391 10888391) (.lf 11099513 12984469))) (.lf 17551227 17551227)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_62_p11 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22909394 22909394) (.lf 23192071 27207782)) (.spT (.lf 22875493 22875493) (.lf 23169444 27162529))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_62 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11120689 11120689) (.lf 11301753 13258249)) (.spT (.lf 11104725 11104725) (.lf 11279786 13236283))) (.lf 17783750 17783750)) (.spT (.spC (.spT (.lf 11088831 11088831) (.lf 11279722 13217009)) (.spT (.lf 11073007 11073007) (.lf 11257798 13206047))) (.lf 17749538 17749538))) (.spC (.spT (.lf 23120592 23120592) (.lf 23381275 27477110)) (.spT (.lf 23084441 23084441) (.lf 23335742 27420194)))) (.spT (.spC (.spT (.spC (.spT (.lf 11057251 11057251) (.lf 11245574 13183861)) (.spT (.lf 11041565 11041565) (.lf 11229173 13167460))) (.lf 17715665 17715665)) (.spT (.spC (.spT (.lf 11025947 11025947) (.lf 11218153 13151916)) (.spT (.lf 11010397 11010397) (.lf 11196306 13130070))) (.lf 17682126 17682126))) (.spC (.spT (.lf 23048677 23048677) (.lf 23316998 27374163)) (.spT (.lf 23013295 23013295) (.lf 23294227 27328622))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10994914 10994914) (.lf 11192027 13113533)) (.spT (.lf 10979499 10979499) (.lf 11175681 13091737))) (.lf 17648916 17648916)) (.spT (.spC (.spT (.lf 10964150 10964150) (.lf 11164703 13080578)) (.spT (.lf 10948867 10948867) (.lf 11153832 13058835))) (.lf 17616033 17616033))) (.spC (.spT (.lf 22978291 22978291) (.lf 23260105 27296722)) (.spT (.lf 22943658 22943658) (.lf 23226049 27251314)))) (.spT (.spC (.spT (.spC (.spT (.lf 10933650 10933650) (.lf 11132105 13040324)) (.spT (.lf 10918499 10918499) (.lf 11121255 13024049))) (.lf 17583471 17583471)) (.spT (.spC (.spT (.lf 10903412 10903412) (.lf 11110342 13006127)) (.spT (.lf 10888391 10888391) (.lf 11099513 12984469))) (.lf 17551227 17551227))) (.spC (.spT (.lf 22909394 22909394) (.lf 23192071 27207782)) (.spT (.lf 22875493 22875493) (.lf 23169444 27162529)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩) (by decide +kernel) c4_B3_sub_62_p0 c4_B3_sub_62_p1) c4_B3_sub_62_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩) (by decide +kernel) c4_B3_sub_62_p3 c4_B3_sub_62_p4) c4_B3_sub_62_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩) (by decide +kernel) c4_B3_sub_62_p6 c4_B3_sub_62_p7) c4_B3_sub_62_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩) (by decide +kernel) c4_B3_sub_62_p9 c4_B3_sub_62_p10) c4_B3_sub_62_p11)))

private theorem c4_B3_sub_63_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10873433 10873433) (.lf 11083313 12971228)) (.spT (.lf 10858539 10858539) (.lf 11072500 12955009))) (.lf 17519296 17519296)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10843708 10843708) (.lf 11061645 12932974)) (.spT (.lf 10828941 10828941) (.lf 11050853 12922182))) (.lf 17487675 17487675)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22841951 22841951) (.lf 23139266 27130451)) (.spT (.lf 22808762 22808762) (.lf 23116647 27085213))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10814236 10814236) (.lf 11035427 12903342)) (.spT (.lf 10799593 10799593) (.lf 11024661 12887192))) (.lf 17456361 17456361)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10785012 10785012) (.lf 11008543 12870506)) (.spT (.lf 10770493 10770493) (.lf 10997793 12854381))) (.lf 17425349 17425349)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22775924 22775924) (.lf 23090354 27036533)) (.spT (.lf 22743432 22743432) (.lf 23067849 27002776))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10756034 10756034) (.lf 10987037 12836288)) (.spT (.lf 10741637 10741637) (.lf 10976307 12820193))) (.lf 17394635 17394635)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10727299 10727299) (.lf 10960255 12802605)) (.spT (.lf 10713022 10713022) (.lf 10949546 12786542))) (.lf 17364217 17364217)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p8 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22711281 22711281) (.lf 23037778 26961841)) (.spT (.lf 22679468 22679468) (.lf 23026524 26928078))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p9 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10698805 10698805) (.lf 10938877 12773022)) (.spT (.lf 10684646 10684646) (.lf 10928184 12751637))) (.lf 17334090 17334090)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p10 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10670547 10670547) (.lf 10912197 12739449)) (.spT (.lf 10656506 10656506) (.lf 10896188 12718105))) (.lf 17304251 17304251)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_63_p11 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22647987 22647987) (.lf 22992859 26887294)) (.spT (.lf 22616836 22616836) (.lf 22959195 26853629))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_63 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10873433 10873433) (.lf 11083313 12971228)) (.spT (.lf 10858539 10858539) (.lf 11072500 12955009))) (.lf 17519296 17519296)) (.spT (.spC (.spT (.lf 10843708 10843708) (.lf 11061645 12932974)) (.spT (.lf 10828941 10828941) (.lf 11050853 12922182))) (.lf 17487675 17487675))) (.spC (.spT (.lf 22841951 22841951) (.lf 23139266 27130451)) (.spT (.lf 22808762 22808762) (.lf 23116647 27085213)))) (.spT (.spC (.spT (.spC (.spT (.lf 10814236 10814236) (.lf 11035427 12903342)) (.spT (.lf 10799593 10799593) (.lf 11024661 12887192))) (.lf 17456361 17456361)) (.spT (.spC (.spT (.lf 10785012 10785012) (.lf 11008543 12870506)) (.spT (.lf 10770493 10770493) (.lf 10997793 12854381))) (.lf 17425349 17425349))) (.spC (.spT (.lf 22775924 22775924) (.lf 23090354 27036533)) (.spT (.lf 22743432 22743432) (.lf 23067849 27002776))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10756034 10756034) (.lf 10987037 12836288)) (.spT (.lf 10741637 10741637) (.lf 10976307 12820193))) (.lf 17394635 17394635)) (.spT (.spC (.spT (.lf 10727299 10727299) (.lf 10960255 12802605)) (.spT (.lf 10713022 10713022) (.lf 10949546 12786542))) (.lf 17364217 17364217))) (.spC (.spT (.lf 22711281 22711281) (.lf 23037778 26961841)) (.spT (.lf 22679468 22679468) (.lf 23026524 26928078)))) (.spT (.spC (.spT (.spC (.spT (.lf 10698805 10698805) (.lf 10938877 12773022)) (.spT (.lf 10684646 10684646) (.lf 10928184 12751637))) (.lf 17334090 17334090)) (.spT (.spC (.spT (.lf 10670547 10670547) (.lf 10912197 12739449)) (.spT (.lf 10656506 10656506) (.lf 10896188 12718105))) (.lf 17304251 17304251))) (.spC (.spT (.lf 22647987 22647987) (.lf 22992859 26887294)) (.spT (.lf 22616836 22616836) (.lf 22959195 26853629)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩) (by decide +kernel) c4_B3_sub_63_p0 c4_B3_sub_63_p1) c4_B3_sub_63_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩) (by decide +kernel) c4_B3_sub_63_p3 c4_B3_sub_63_p4) c4_B3_sub_63_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩) (by decide +kernel) c4_B3_sub_63_p6 c4_B3_sub_63_p7) c4_B3_sub_63_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩) (by decide +kernel) c4_B3_sub_63_p9 c4_B3_sub_63_p10) c4_B3_sub_63_p11)))

private theorem c4_B3_sub_64_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10642523 10642523) (.lf 10890699 12704438)) (.spT (.lf 10628598 10628598) (.lf 10874723 12688461))) (.lf 17274696 17274696)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10614731 10614731) (.lf 10864113 12676310)) (.spT (.lf 10600921 10600921) (.lf 10853483 12655049))) (.lf 17245423 17245423)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22586011 22586011) (.lf 22936342 26812763)) (.spT (.lf 22555507 22555507) (.lf 22913965 26768009))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10587167 10587167) (.lf 10837605 12638857)) (.spT (.lf 10573471 10573471) (.lf 10832298 12628242))) (.lf 17216428 17216428)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10559830 10559830) (.lf 10816417 12605505)) (.spT (.lf 10546245 10546245) (.lf 10805823 12594911))) (.lf 17187707 17187707)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22525321 22525321) (.lf 22902722 26739444)) (.spT (.lf 22495448 22495448) (.lf 22869238 26694799))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10532716 10532716) (.lf 10791264 12574437)) (.spT (.lf 10519241 10519241) (.lf 10780736 12563909))) (.lf 17159257 17159257)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10505822 10505822) (.lf 10770156 12547659)) (.spT (.lf 10492457 10492457) (.lf 10759649 12531898))) (.lf 17131076 17131076)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p8 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22465886 22465886) (.lf 22839149 26661165)) (.spT (.lf 22436631 22436631) (.lf 22816823 26627676))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p9 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10479147 10479147) (.lf 10749590 12519561)) (.spT (.lf 10465890 10465890) (.lf 10739102 12503830))) (.lf 17103160 17103160)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p10 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10452687 10452687) (.lf 10723402 12486566)) (.spT (.lf 10439537 10439537) (.lf 10712935 12470866))) (.lf 17075505 17075505)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_64_p11 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22407678 22407678) (.lf 22791088 26590905)) (.spT (.lf 22379025 22379025) (.lf 22779982 26557585))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_64 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10642523 10642523) (.lf 10890699 12704438)) (.spT (.lf 10628598 10628598) (.lf 10874723 12688461))) (.lf 17274696 17274696)) (.spT (.spC (.spT (.lf 10614731 10614731) (.lf 10864113 12676310)) (.spT (.lf 10600921 10600921) (.lf 10853483 12655049))) (.lf 17245423 17245423))) (.spC (.spT (.lf 22586011 22586011) (.lf 22936342 26812763)) (.spT (.lf 22555507 22555507) (.lf 22913965 26768009)))) (.spT (.spC (.spT (.spC (.spT (.lf 10587167 10587167) (.lf 10837605 12638857)) (.spT (.lf 10573471 10573471) (.lf 10832298 12628242))) (.lf 17216428 17216428)) (.spT (.spC (.spT (.lf 10559830 10559830) (.lf 10816417 12605505)) (.spT (.lf 10546245 10546245) (.lf 10805823 12594911))) (.lf 17187707 17187707))) (.spC (.spT (.lf 22525321 22525321) (.lf 22902722 26739444)) (.spT (.lf 22495448 22495448) (.lf 22869238 26694799))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10532716 10532716) (.lf 10791264 12574437)) (.spT (.lf 10519241 10519241) (.lf 10780736 12563909))) (.lf 17159257 17159257)) (.spT (.spC (.spT (.lf 10505822 10505822) (.lf 10770156 12547659)) (.spT (.lf 10492457 10492457) (.lf 10759649 12531898))) (.lf 17131076 17131076))) (.spC (.spT (.lf 22465886 22465886) (.lf 22839149 26661165)) (.spT (.lf 22436631 22436631) (.lf 22816823 26627676)))) (.spT (.spC (.spT (.spC (.spT (.lf 10479147 10479147) (.lf 10749590 12519561)) (.spT (.lf 10465890 10465890) (.lf 10739102 12503830))) (.lf 17103160 17103160)) (.spT (.spC (.spT (.lf 10452687 10452687) (.lf 10723402 12486566)) (.spT (.lf 10439537 10439537) (.lf 10712935 12470866))) (.lf 17075505 17075505))) (.spC (.spT (.lf 22407678 22407678) (.lf 22791088 26590905)) (.spT (.lf 22379025 22379025) (.lf 22779982 26557585)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩) (by decide +kernel) c4_B3_sub_64_p0 c4_B3_sub_64_p1) c4_B3_sub_64_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩) (by decide +kernel) c4_B3_sub_64_p3 c4_B3_sub_64_p4) c4_B3_sub_64_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩) (by decide +kernel) c4_B3_sub_64_p6 c4_B3_sub_64_p7) c4_B3_sub_64_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩) (by decide +kernel) c4_B3_sub_64_p9 c4_B3_sub_64_p10) c4_B3_sub_64_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11120689 11120689) (.lf 11301753 13258249)) (.spT (.lf 11104725 11104725) (.lf 11279786 13236283))) (.lf 17783750 17783750)) (.spT (.spC (.spT (.lf 11088831 11088831) (.lf 11279722 13217009)) (.spT (.lf 11073007 11073007) (.lf 11257798 13206047))) (.lf 17749538 17749538))) (.spC (.spT (.lf 23120592 23120592) (.lf 23381275 27477110)) (.spT (.lf 23084441 23084441) (.lf 23335742 27420194)))) (.spT (.spC (.spT (.spC (.spT (.lf 11057251 11057251) (.lf 11245574 13183861)) (.spT (.lf 11041565 11041565) (.lf 11229173 13167460))) (.lf 17715665 17715665)) (.spT (.spC (.spT (.lf 11025947 11025947) (.lf 11218153 13151916)) (.spT (.lf 11010397 11010397) (.lf 11196306 13130070))) (.lf 17682126 17682126))) (.spC (.spT (.lf 23048677 23048677) (.lf 23316998 27374163)) (.spT (.lf 23013295 23013295) (.lf 23294227 27328622))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10994914 10994914) (.lf 11192027 13113533)) (.spT (.lf 10979499 10979499) (.lf 11175681 13091737))) (.lf 17648916 17648916)) (.spT (.spC (.spT (.lf 10964150 10964150) (.lf 11164703 13080578)) (.spT (.lf 10948867 10948867) (.lf 11153832 13058835))) (.lf 17616033 17616033))) (.spC (.spT (.lf 22978291 22978291) (.lf 23260105 27296722)) (.spT (.lf 22943658 22943658) (.lf 23226049 27251314)))) (.spT (.spC (.spT (.spC (.spT (.lf 10933650 10933650) (.lf 11132105 13040324)) (.spT (.lf 10918499 10918499) (.lf 11121255 13024049))) (.lf 17583471 17583471)) (.spT (.spC (.spT (.lf 10903412 10903412) (.lf 11110342 13006127)) (.spT (.lf 10888391 10888391) (.lf 11099513 12984469))) (.lf 17551227 17551227))) (.spC (.spT (.lf 22909394 22909394) (.lf 23192071 27207782)) (.spT (.lf 22875493 22875493) (.lf 23169444 27162529)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10873433 10873433) (.lf 11083313 12971228)) (.spT (.lf 10858539 10858539) (.lf 11072500 12955009))) (.lf 17519296 17519296)) (.spT (.spC (.spT (.lf 10843708 10843708) (.lf 11061645 12932974)) (.spT (.lf 10828941 10828941) (.lf 11050853 12922182))) (.lf 17487675 17487675))) (.spC (.spT (.lf 22841951 22841951) (.lf 23139266 27130451)) (.spT (.lf 22808762 22808762) (.lf 23116647 27085213)))) (.spT (.spC (.spT (.spC (.spT (.lf 10814236 10814236) (.lf 11035427 12903342)) (.spT (.lf 10799593 10799593) (.lf 11024661 12887192))) (.lf 17456361 17456361)) (.spT (.spC (.spT (.lf 10785012 10785012) (.lf 11008543 12870506)) (.spT (.lf 10770493 10770493) (.lf 10997793 12854381))) (.lf 17425349 17425349))) (.spC (.spT (.lf 22775924 22775924) (.lf 23090354 27036533)) (.spT (.lf 22743432 22743432) (.lf 23067849 27002776))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10756034 10756034) (.lf 10987037 12836288)) (.spT (.lf 10741637 10741637) (.lf 10976307 12820193))) (.lf 17394635 17394635)) (.spT (.spC (.spT (.lf 10727299 10727299) (.lf 10960255 12802605)) (.spT (.lf 10713022 10713022) (.lf 10949546 12786542))) (.lf 17364217 17364217))) (.spC (.spT (.lf 22711281 22711281) (.lf 23037778 26961841)) (.spT (.lf 22679468 22679468) (.lf 23026524 26928078)))) (.spT (.spC (.spT (.spC (.spT (.lf 10698805 10698805) (.lf 10938877 12773022)) (.spT (.lf 10684646 10684646) (.lf 10928184 12751637))) (.lf 17334090 17334090)) (.spT (.spC (.spT (.lf 10670547 10670547) (.lf 10912197 12739449)) (.spT (.lf 10656506 10656506) (.lf 10896188 12718105))) (.lf 17304251 17304251))) (.spC (.spT (.lf 22647987 22647987) (.lf 22992859 26887294)) (.spT (.lf 22616836 22616836) (.lf 22959195 26853629)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10642523 10642523) (.lf 10890699 12704438)) (.spT (.lf 10628598 10628598) (.lf 10874723 12688461))) (.lf 17274696 17274696)) (.spT (.spC (.spT (.lf 10614731 10614731) (.lf 10864113 12676310)) (.spT (.lf 10600921 10600921) (.lf 10853483 12655049))) (.lf 17245423 17245423))) (.spC (.spT (.lf 22586011 22586011) (.lf 22936342 26812763)) (.spT (.lf 22555507 22555507) (.lf 22913965 26768009)))) (.spT (.spC (.spT (.spC (.spT (.lf 10587167 10587167) (.lf 10837605 12638857)) (.spT (.lf 10573471 10573471) (.lf 10832298 12628242))) (.lf 17216428 17216428)) (.spT (.spC (.spT (.lf 10559830 10559830) (.lf 10816417 12605505)) (.spT (.lf 10546245 10546245) (.lf 10805823 12594911))) (.lf 17187707 17187707))) (.spC (.spT (.lf 22525321 22525321) (.lf 22902722 26739444)) (.spT (.lf 22495448 22495448) (.lf 22869238 26694799))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10532716 10532716) (.lf 10791264 12574437)) (.spT (.lf 10519241 10519241) (.lf 10780736 12563909))) (.lf 17159257 17159257)) (.spT (.spC (.spT (.lf 10505822 10505822) (.lf 10770156 12547659)) (.spT (.lf 10492457 10492457) (.lf 10759649 12531898))) (.lf 17131076 17131076))) (.spC (.spT (.lf 22465886 22465886) (.lf 22839149 26661165)) (.spT (.lf 22436631 22436631) (.lf 22816823 26627676)))) (.spT (.spC (.spT (.spC (.spT (.lf 10479147 10479147) (.lf 10749590 12519561)) (.spT (.lf 10465890 10465890) (.lf 10739102 12503830))) (.lf 17103160 17103160)) (.spT (.spC (.spT (.lf 10452687 10452687) (.lf 10723402 12486566)) (.spT (.lf 10439537 10439537) (.lf 10712935 12470866))) (.lf 17075505 17075505))) (.spC (.spT (.lf 22407678 22407678) (.lf 22791088 26590905)) (.spT (.lf 22379025 22379025) (.lf 22779982 26557585)))))) = true) :=
  ⟨c4_B3_sub_62, c4_B3_sub_63, c4_B3_sub_64⟩

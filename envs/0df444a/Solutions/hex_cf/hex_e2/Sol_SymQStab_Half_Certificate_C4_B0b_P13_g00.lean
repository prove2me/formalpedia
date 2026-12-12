-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P13_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:15:20.421964+00:00
-- url     : https://prove2.me/submissions/d5819c5f-a26a-4e0a-97f2-d064c66f53f8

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

private theorem c4_B0b_sub_207_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14855009 14855009) (.lf 16127795 16177835)) (.spT (.lf 14851380 14851380) (.lf 16119924 16169964))) (.lf 21347861 21347861)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14847775 14847775) (.lf 16119924 16163360)) (.spT (.lf 14844196 14844196) (.lf 16119924 16163360))) (.lf 21337500 21337500)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26543597 26543597) (.lf 29090424 29178283)) (.spT (.lf 26530714 26530714) (.lf 29076227 29164086))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14840641 14840641) (.lf 16112053 16154248)) (.spT (.lf 14837111 14837111) (.lf 16112053 16154248))) (.lf 21327281 21327281)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14833605 14833605) (.lf 16104190 16147651)) (.spT (.lf 14830124 14830124) (.lf 16104190 16147651))) (.lf 21317205 21317205)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26518008 26518008) (.lf 29062029 29149871)) (.spT (.lf 26505479 26505479) (.lf 29047846 29135687))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14826668 14826668) (.lf 16096334 16139817)) (.spT (.lf 14823237 14823237) (.lf 16096334 16139817))) (.lf 21307270 21307270)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14819830 14819830) (.lf 16088478 16131965)) (.spT (.lf 14816447 14816447) (.lf 16088478 16131965))) (.lf 21297477 21297477)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26493126 26493126) (.lf 29033676 29121500)) (.spT (.lf 26480949 26480949) (.lf 29019506 29107330))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14813089 14813089) (.lf 16080623 16124122)) (.spT (.lf 14809756 14809756) (.lf 16080623 16124122))) (.lf 21287824 21287824)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14806447 14806447) (.lf 16072771 16116274)) (.spT (.lf 14803162 14803162) (.lf 16072771 16116274))) (.lf 21278312 21278312)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_207_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26468948 26468948) (.lf 29005337 29089082)) (.spT (.lf 26457120 26457120) (.lf 28991174 29074920))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_207 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14855009 14855009) (.lf 16127795 16177835)) (.spT (.lf 14851380 14851380) (.lf 16119924 16169964))) (.lf 21347861 21347861)) (.spT (.spC (.spT (.lf 14847775 14847775) (.lf 16119924 16163360)) (.spT (.lf 14844196 14844196) (.lf 16119924 16163360))) (.lf 21337500 21337500))) (.spC (.spT (.lf 26543597 26543597) (.lf 29090424 29178283)) (.spT (.lf 26530714 26530714) (.lf 29076227 29164086)))) (.spT (.spC (.spT (.spC (.spT (.lf 14840641 14840641) (.lf 16112053 16154248)) (.spT (.lf 14837111 14837111) (.lf 16112053 16154248))) (.lf 21327281 21327281)) (.spT (.spC (.spT (.lf 14833605 14833605) (.lf 16104190 16147651)) (.spT (.lf 14830124 14830124) (.lf 16104190 16147651))) (.lf 21317205 21317205))) (.spC (.spT (.lf 26518008 26518008) (.lf 29062029 29149871)) (.spT (.lf 26505479 26505479) (.lf 29047846 29135687))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14826668 14826668) (.lf 16096334 16139817)) (.spT (.lf 14823237 14823237) (.lf 16096334 16139817))) (.lf 21307270 21307270)) (.spT (.spC (.spT (.lf 14819830 14819830) (.lf 16088478 16131965)) (.spT (.lf 14816447 14816447) (.lf 16088478 16131965))) (.lf 21297477 21297477))) (.spC (.spT (.lf 26493126 26493126) (.lf 29033676 29121500)) (.spT (.lf 26480949 26480949) (.lf 29019506 29107330)))) (.spT (.spC (.spT (.spC (.spT (.lf 14813089 14813089) (.lf 16080623 16124122)) (.spT (.lf 14809756 14809756) (.lf 16080623 16124122))) (.lf 21287824 21287824)) (.spT (.spC (.spT (.lf 14806447 14806447) (.lf 16072771 16116274)) (.spT (.lf 14803162 14803162) (.lf 16072771 16116274))) (.lf 21278312 21278312))) (.spC (.spT (.lf 26468948 26468948) (.lf 29005337 29089082)) (.spT (.lf 26457120 26457120) (.lf 28991174 29074920)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩) (by decide +kernel) c4_B0b_sub_207_p0 c4_B0b_sub_207_p1) c4_B0b_sub_207_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩) (by decide +kernel) c4_B0b_sub_207_p3 c4_B0b_sub_207_p4) c4_B0b_sub_207_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩) (by decide +kernel) c4_B0b_sub_207_p6 c4_B0b_sub_207_p7) c4_B0b_sub_207_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩) (by decide +kernel) c4_B0b_sub_207_p9 c4_B0b_sub_207_p10) c4_B0b_sub_207_p11)))

private theorem c4_B0b_sub_208_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14799902 14799902) (.lf 16072752 16116276)) (.spT (.lf 14796665 14796665) (.lf 16064907 16108432))) (.lf 21268940 21268940)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14793454 14793454) (.lf 16064907 16107169)) (.spT (.lf 14790266 14790266) (.lf 16057063 16099325))) (.lf 21259707 21259707)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26445467 26445467) (.lf 28991139 29074871)) (.spT (.lf 26433988 26433988) (.lf 28976990 29060722))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14787103 14787103) (.lf 16057063 16100613)) (.spT (.lf 14783963 14783963) (.lf 16049227 16092777))) (.lf 21250614 21250614)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14780848 14780848) (.lf 16049227 16091515)) (.spT (.lf 14777757 14777757) (.lf 16049227 16091515))) (.lf 21241659 21241659)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26422681 26422681) (.lf 28962841 29046559)) (.spT (.lf 26411547 26411547) (.lf 28948706 29032424))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14774690 14774690) (.lf 16041398 16082443)) (.spT (.lf 14771647 14771647) (.lf 16041398 16082443))) (.lf 21232843 21232843)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14768628 14768628) (.lf 16033565 16073350)) (.spT (.lf 14765633 14765633) (.lf 16033565 16073350))) (.lf 21224165 21224165)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26400585 26400585) (.lf 28934585 29020813)) (.spT (.lf 26389795 26389795) (.lf 28920457 29006685))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14762662 14762662) (.lf 16033565 16066802)) (.spT (.lf 14759715 14759715) (.lf 16025740 16066802))) (.lf 21215624 21215624)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14756791 14756791) (.lf 16025736 16066802)) (.spT (.lf 14753892 14753892) (.lf 16017915 16058981))) (.lf 21207221 21207221)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_208_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26379176 26379176) (.lf 28920457 28992543)) (.spT (.lf 26368727 26368727) (.lf 28906342 28978429))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_208 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14799902 14799902) (.lf 16072752 16116276)) (.spT (.lf 14796665 14796665) (.lf 16064907 16108432))) (.lf 21268940 21268940)) (.spT (.spC (.spT (.lf 14793454 14793454) (.lf 16064907 16107169)) (.spT (.lf 14790266 14790266) (.lf 16057063 16099325))) (.lf 21259707 21259707))) (.spC (.spT (.lf 26445467 26445467) (.lf 28991139 29074871)) (.spT (.lf 26433988 26433988) (.lf 28976990 29060722)))) (.spT (.spC (.spT (.spC (.spT (.lf 14787103 14787103) (.lf 16057063 16100613)) (.spT (.lf 14783963 14783963) (.lf 16049227 16092777))) (.lf 21250614 21250614)) (.spT (.spC (.spT (.lf 14780848 14780848) (.lf 16049227 16091515)) (.spT (.lf 14777757 14777757) (.lf 16049227 16091515))) (.lf 21241659 21241659))) (.spC (.spT (.lf 26422681 26422681) (.lf 28962841 29046559)) (.spT (.lf 26411547 26411547) (.lf 28948706 29032424))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14774690 14774690) (.lf 16041398 16082443)) (.spT (.lf 14771647 14771647) (.lf 16041398 16082443))) (.lf 21232843 21232843)) (.spT (.spC (.spT (.lf 14768628 14768628) (.lf 16033565 16073350)) (.spT (.lf 14765633 14765633) (.lf 16033565 16073350))) (.lf 21224165 21224165))) (.spC (.spT (.lf 26400585 26400585) (.lf 28934585 29020813)) (.spT (.lf 26389795 26389795) (.lf 28920457 29006685)))) (.spT (.spC (.spT (.spC (.spT (.lf 14762662 14762662) (.lf 16033565 16066802)) (.spT (.lf 14759715 14759715) (.lf 16025740 16066802))) (.lf 21215624 21215624)) (.spT (.spC (.spT (.lf 14756791 14756791) (.lf 16025736 16066802)) (.spT (.lf 14753892 14753892) (.lf 16017915 16058981))) (.lf 21207221 21207221))) (.spC (.spT (.lf 26379176 26379176) (.lf 28920457 28992543)) (.spT (.lf 26368727 26368727) (.lf 28906342 28978429)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩) (by decide +kernel) c4_B0b_sub_208_p0 c4_B0b_sub_208_p1) c4_B0b_sub_208_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩) (by decide +kernel) c4_B0b_sub_208_p3 c4_B0b_sub_208_p4) c4_B0b_sub_208_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩) (by decide +kernel) c4_B0b_sub_208_p6 c4_B0b_sub_208_p7) c4_B0b_sub_208_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩) (by decide +kernel) c4_B0b_sub_208_p9 c4_B0b_sub_208_p10) c4_B0b_sub_208_p11)))

private theorem c4_B0b_sub_209_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14751016 14751016) (.lf 16019816 16052980)) (.spT (.lf 14748164 14748164) (.lf 16011998 16052980))) (.lf 21198954 21198954)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14745336 14745336) (.lf 16011998 16051722)) (.spT (.lf 14742531 14742531) (.lf 16011998 16043903))) (.lf 21190825 21190825)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26358449 26358449) (.lf 28895658 28967638)) (.spT (.lf 26348340 26348340) (.lf 28881555 28953535))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14739750 14739750) (.lf 16004180 16043912)) (.spT (.lf 14736993 14736993) (.lf 16004180 16043912))) (.lf 21182831 21182831)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14734259 14734259) (.lf 16004180 16036098)) (.spT (.lf 14731549 14731549) (.lf 15996365 16036098))) (.lf 21174973 21174973)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26338400 26338400) (.lf 28867453 28939426)) (.spT (.lf 26328630 26328630) (.lf 28867453 28939426))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14728862 14728862) (.lf 15996373 16028307)) (.spT (.lf 14726199 14726199) (.lf 15996373 16028307))) (.lf 21167250 21167250)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14723560 14723560) (.lf 15988566 16020503)) (.spT (.lf 14720944 14720944) (.lf 15988566 16020503))) (.lf 21159662 21159662)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26319028 26319028) (.lf 28853371 28925325)) (.spT (.lf 26309594 26309594) (.lf 28839290 28911243))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14718351 14718351) (.lf 15988562 16020512)) (.spT (.lf 14715782 14715782) (.lf 15980759 16012709))) (.lf 21152210 21152210)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14713236 14713236) (.lf 15980755 16012709)) (.spT (.lf 14710713 14710713) (.lf 15980755 16012709))) (.lf 21144892 21144892)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_209_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26300327 26300327) (.lf 28839283 28897155)) (.spT (.lf 26291228 26291228) (.lf 28825208 28883080))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_209 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14751016 14751016) (.lf 16019816 16052980)) (.spT (.lf 14748164 14748164) (.lf 16011998 16052980))) (.lf 21198954 21198954)) (.spT (.spC (.spT (.lf 14745336 14745336) (.lf 16011998 16051722)) (.spT (.lf 14742531 14742531) (.lf 16011998 16043903))) (.lf 21190825 21190825))) (.spC (.spT (.lf 26358449 26358449) (.lf 28895658 28967638)) (.spT (.lf 26348340 26348340) (.lf 28881555 28953535)))) (.spT (.spC (.spT (.spC (.spT (.lf 14739750 14739750) (.lf 16004180 16043912)) (.spT (.lf 14736993 14736993) (.lf 16004180 16043912))) (.lf 21182831 21182831)) (.spT (.spC (.spT (.lf 14734259 14734259) (.lf 16004180 16036098)) (.spT (.lf 14731549 14731549) (.lf 15996365 16036098))) (.lf 21174973 21174973))) (.spC (.spT (.lf 26338400 26338400) (.lf 28867453 28939426)) (.spT (.lf 26328630 26328630) (.lf 28867453 28939426))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14728862 14728862) (.lf 15996373 16028307)) (.spT (.lf 14726199 14726199) (.lf 15996373 16028307))) (.lf 21167250 21167250)) (.spT (.spC (.spT (.lf 14723560 14723560) (.lf 15988566 16020503)) (.spT (.lf 14720944 14720944) (.lf 15988566 16020503))) (.lf 21159662 21159662))) (.spC (.spT (.lf 26319028 26319028) (.lf 28853371 28925325)) (.spT (.lf 26309594 26309594) (.lf 28839290 28911243)))) (.spT (.spC (.spT (.spC (.spT (.lf 14718351 14718351) (.lf 15988562 16020512)) (.spT (.lf 14715782 14715782) (.lf 15980759 16012709))) (.lf 21152210 21152210)) (.spT (.spC (.spT (.lf 14713236 14713236) (.lf 15980755 16012709)) (.spT (.lf 14710713 14710713) (.lf 15980755 16012709))) (.lf 21144892 21144892))) (.spC (.spT (.lf 26300327 26300327) (.lf 28839283 28897155)) (.spT (.lf 26291228 26291228) (.lf 28825208 28883080)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩) (by decide +kernel) c4_B0b_sub_209_p0 c4_B0b_sub_209_p1) c4_B0b_sub_209_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩) (by decide +kernel) c4_B0b_sub_209_p3 c4_B0b_sub_209_p4) c4_B0b_sub_209_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩) (by decide +kernel) c4_B0b_sub_209_p6 c4_B0b_sub_209_p7) c4_B0b_sub_209_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩) (by decide +kernel) c4_B0b_sub_209_p9 c4_B0b_sub_209_p10) c4_B0b_sub_209_p11)))

private theorem c4_B0b_sub_210_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14708214 14708214) (.lf 15972986 16010253)) (.spT (.lf 14705738 14705738) (.lf 15972986 16002454))) (.lf 21137707 21137707)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14703285 14703285) (.lf 15972983 16002454)) (.spT (.lf 14700856 14700856) (.lf 15965187 15994658))) (.lf 21130657 21130657)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26282295 26282295) (.lf 28811188 28871578)) (.spT (.lf 26273529 26273529) (.lf 28811188 28871578))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14698450 14698450) (.lf 15965187 15994667)) (.spT (.lf 14696067 14696067) (.lf 15965187 15994667))) (.lf 21123740 21123740)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14693707 14693707) (.lf 15957395 15986875)) (.spT (.lf 14691370 14691370) (.lf 15957395 15986875))) (.lf 21116957 21116957)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26264929 26264929) (.lf 28797127 28857510)) (.spT (.lf 26256494 26256494) (.lf 28783066 28843449))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14689056 14689056) (.lf 15957395 15986888)) (.spT (.lf 14686766 14686766) (.lf 15949607 15979100))) (.lf 21110306 21110306)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14684498 14684498) (.lf 15949607 15977846)) (.spT (.lf 14682254 14682254) (.lf 15949607 15977846))) (.lf 21103788 21103788)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26248225 26248225) (.lf 28783066 28843435)) (.spT (.lf 26240120 26240120) (.lf 28769018 28829388))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14680032 14680032) (.lf 15941820 15971320)) (.spT (.lf 14677834 14677834) (.lf 15941820 15971320))) (.lf 21097403 21097403)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14675658 14675658) (.lf 15941816 15971320)) (.spT (.lf 14673506 14673506) (.lf 15941816 15971320))) (.lf 21091149 21091149)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_210_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26232181 26232181) (.lf 28769012 28829374)) (.spT (.lf 26224405 26224405) (.lf 28754971 28815333))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_210 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14708214 14708214) (.lf 15972986 16010253)) (.spT (.lf 14705738 14705738) (.lf 15972986 16002454))) (.lf 21137707 21137707)) (.spT (.spC (.spT (.lf 14703285 14703285) (.lf 15972983 16002454)) (.spT (.lf 14700856 14700856) (.lf 15965187 15994658))) (.lf 21130657 21130657))) (.spC (.spT (.lf 26282295 26282295) (.lf 28811188 28871578)) (.spT (.lf 26273529 26273529) (.lf 28811188 28871578)))) (.spT (.spC (.spT (.spC (.spT (.lf 14698450 14698450) (.lf 15965187 15994667)) (.spT (.lf 14696067 14696067) (.lf 15965187 15994667))) (.lf 21123740 21123740)) (.spT (.spC (.spT (.lf 14693707 14693707) (.lf 15957395 15986875)) (.spT (.lf 14691370 14691370) (.lf 15957395 15986875))) (.lf 21116957 21116957))) (.spC (.spT (.lf 26264929 26264929) (.lf 28797127 28857510)) (.spT (.lf 26256494 26256494) (.lf 28783066 28843449))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14689056 14689056) (.lf 15957395 15986888)) (.spT (.lf 14686766 14686766) (.lf 15949607 15979100))) (.lf 21110306 21110306)) (.spT (.spC (.spT (.lf 14684498 14684498) (.lf 15949607 15977846)) (.spT (.lf 14682254 14682254) (.lf 15949607 15977846))) (.lf 21103788 21103788))) (.spC (.spT (.lf 26248225 26248225) (.lf 28783066 28843435)) (.spT (.lf 26240120 26240120) (.lf 28769018 28829388)))) (.spT (.spC (.spT (.spC (.spT (.lf 14680032 14680032) (.lf 15941820 15971320)) (.spT (.lf 14677834 14677834) (.lf 15941820 15971320))) (.lf 21097403 21097403)) (.spT (.spC (.spT (.lf 14675658 14675658) (.lf 15941816 15971320)) (.spT (.lf 14673506 14673506) (.lf 15941816 15971320))) (.lf 21091149 21091149))) (.spC (.spT (.lf 26232181 26232181) (.lf 28769012 28829374)) (.spT (.lf 26224405 26224405) (.lf 28754971 28815333)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩) (by decide +kernel) c4_B0b_sub_210_p0 c4_B0b_sub_210_p1) c4_B0b_sub_210_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩) (by decide +kernel) c4_B0b_sub_210_p3 c4_B0b_sub_210_p4) c4_B0b_sub_210_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩) (by decide +kernel) c4_B0b_sub_210_p6 c4_B0b_sub_210_p7) c4_B0b_sub_210_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩) (by decide +kernel) c4_B0b_sub_210_p9 c4_B0b_sub_210_p10) c4_B0b_sub_210_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14855009 14855009) (.lf 16127795 16177835)) (.spT (.lf 14851380 14851380) (.lf 16119924 16169964))) (.lf 21347861 21347861)) (.spT (.spC (.spT (.lf 14847775 14847775) (.lf 16119924 16163360)) (.spT (.lf 14844196 14844196) (.lf 16119924 16163360))) (.lf 21337500 21337500))) (.spC (.spT (.lf 26543597 26543597) (.lf 29090424 29178283)) (.spT (.lf 26530714 26530714) (.lf 29076227 29164086)))) (.spT (.spC (.spT (.spC (.spT (.lf 14840641 14840641) (.lf 16112053 16154248)) (.spT (.lf 14837111 14837111) (.lf 16112053 16154248))) (.lf 21327281 21327281)) (.spT (.spC (.spT (.lf 14833605 14833605) (.lf 16104190 16147651)) (.spT (.lf 14830124 14830124) (.lf 16104190 16147651))) (.lf 21317205 21317205))) (.spC (.spT (.lf 26518008 26518008) (.lf 29062029 29149871)) (.spT (.lf 26505479 26505479) (.lf 29047846 29135687))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14826668 14826668) (.lf 16096334 16139817)) (.spT (.lf 14823237 14823237) (.lf 16096334 16139817))) (.lf 21307270 21307270)) (.spT (.spC (.spT (.lf 14819830 14819830) (.lf 16088478 16131965)) (.spT (.lf 14816447 14816447) (.lf 16088478 16131965))) (.lf 21297477 21297477))) (.spC (.spT (.lf 26493126 26493126) (.lf 29033676 29121500)) (.spT (.lf 26480949 26480949) (.lf 29019506 29107330)))) (.spT (.spC (.spT (.spC (.spT (.lf 14813089 14813089) (.lf 16080623 16124122)) (.spT (.lf 14809756 14809756) (.lf 16080623 16124122))) (.lf 21287824 21287824)) (.spT (.spC (.spT (.lf 14806447 14806447) (.lf 16072771 16116274)) (.spT (.lf 14803162 14803162) (.lf 16072771 16116274))) (.lf 21278312 21278312))) (.spC (.spT (.lf 26468948 26468948) (.lf 29005337 29089082)) (.spT (.lf 26457120 26457120) (.lf 28991174 29074920)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14799902 14799902) (.lf 16072752 16116276)) (.spT (.lf 14796665 14796665) (.lf 16064907 16108432))) (.lf 21268940 21268940)) (.spT (.spC (.spT (.lf 14793454 14793454) (.lf 16064907 16107169)) (.spT (.lf 14790266 14790266) (.lf 16057063 16099325))) (.lf 21259707 21259707))) (.spC (.spT (.lf 26445467 26445467) (.lf 28991139 29074871)) (.spT (.lf 26433988 26433988) (.lf 28976990 29060722)))) (.spT (.spC (.spT (.spC (.spT (.lf 14787103 14787103) (.lf 16057063 16100613)) (.spT (.lf 14783963 14783963) (.lf 16049227 16092777))) (.lf 21250614 21250614)) (.spT (.spC (.spT (.lf 14780848 14780848) (.lf 16049227 16091515)) (.spT (.lf 14777757 14777757) (.lf 16049227 16091515))) (.lf 21241659 21241659))) (.spC (.spT (.lf 26422681 26422681) (.lf 28962841 29046559)) (.spT (.lf 26411547 26411547) (.lf 28948706 29032424))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14774690 14774690) (.lf 16041398 16082443)) (.spT (.lf 14771647 14771647) (.lf 16041398 16082443))) (.lf 21232843 21232843)) (.spT (.spC (.spT (.lf 14768628 14768628) (.lf 16033565 16073350)) (.spT (.lf 14765633 14765633) (.lf 16033565 16073350))) (.lf 21224165 21224165))) (.spC (.spT (.lf 26400585 26400585) (.lf 28934585 29020813)) (.spT (.lf 26389795 26389795) (.lf 28920457 29006685)))) (.spT (.spC (.spT (.spC (.spT (.lf 14762662 14762662) (.lf 16033565 16066802)) (.spT (.lf 14759715 14759715) (.lf 16025740 16066802))) (.lf 21215624 21215624)) (.spT (.spC (.spT (.lf 14756791 14756791) (.lf 16025736 16066802)) (.spT (.lf 14753892 14753892) (.lf 16017915 16058981))) (.lf 21207221 21207221))) (.spC (.spT (.lf 26379176 26379176) (.lf 28920457 28992543)) (.spT (.lf 26368727 26368727) (.lf 28906342 28978429)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14751016 14751016) (.lf 16019816 16052980)) (.spT (.lf 14748164 14748164) (.lf 16011998 16052980))) (.lf 21198954 21198954)) (.spT (.spC (.spT (.lf 14745336 14745336) (.lf 16011998 16051722)) (.spT (.lf 14742531 14742531) (.lf 16011998 16043903))) (.lf 21190825 21190825))) (.spC (.spT (.lf 26358449 26358449) (.lf 28895658 28967638)) (.spT (.lf 26348340 26348340) (.lf 28881555 28953535)))) (.spT (.spC (.spT (.spC (.spT (.lf 14739750 14739750) (.lf 16004180 16043912)) (.spT (.lf 14736993 14736993) (.lf 16004180 16043912))) (.lf 21182831 21182831)) (.spT (.spC (.spT (.lf 14734259 14734259) (.lf 16004180 16036098)) (.spT (.lf 14731549 14731549) (.lf 15996365 16036098))) (.lf 21174973 21174973))) (.spC (.spT (.lf 26338400 26338400) (.lf 28867453 28939426)) (.spT (.lf 26328630 26328630) (.lf 28867453 28939426))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14728862 14728862) (.lf 15996373 16028307)) (.spT (.lf 14726199 14726199) (.lf 15996373 16028307))) (.lf 21167250 21167250)) (.spT (.spC (.spT (.lf 14723560 14723560) (.lf 15988566 16020503)) (.spT (.lf 14720944 14720944) (.lf 15988566 16020503))) (.lf 21159662 21159662))) (.spC (.spT (.lf 26319028 26319028) (.lf 28853371 28925325)) (.spT (.lf 26309594 26309594) (.lf 28839290 28911243)))) (.spT (.spC (.spT (.spC (.spT (.lf 14718351 14718351) (.lf 15988562 16020512)) (.spT (.lf 14715782 14715782) (.lf 15980759 16012709))) (.lf 21152210 21152210)) (.spT (.spC (.spT (.lf 14713236 14713236) (.lf 15980755 16012709)) (.spT (.lf 14710713 14710713) (.lf 15980755 16012709))) (.lf 21144892 21144892))) (.spC (.spT (.lf 26300327 26300327) (.lf 28839283 28897155)) (.spT (.lf 26291228 26291228) (.lf 28825208 28883080)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14708214 14708214) (.lf 15972986 16010253)) (.spT (.lf 14705738 14705738) (.lf 15972986 16002454))) (.lf 21137707 21137707)) (.spT (.spC (.spT (.lf 14703285 14703285) (.lf 15972983 16002454)) (.spT (.lf 14700856 14700856) (.lf 15965187 15994658))) (.lf 21130657 21130657))) (.spC (.spT (.lf 26282295 26282295) (.lf 28811188 28871578)) (.spT (.lf 26273529 26273529) (.lf 28811188 28871578)))) (.spT (.spC (.spT (.spC (.spT (.lf 14698450 14698450) (.lf 15965187 15994667)) (.spT (.lf 14696067 14696067) (.lf 15965187 15994667))) (.lf 21123740 21123740)) (.spT (.spC (.spT (.lf 14693707 14693707) (.lf 15957395 15986875)) (.spT (.lf 14691370 14691370) (.lf 15957395 15986875))) (.lf 21116957 21116957))) (.spC (.spT (.lf 26264929 26264929) (.lf 28797127 28857510)) (.spT (.lf 26256494 26256494) (.lf 28783066 28843449))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14689056 14689056) (.lf 15957395 15986888)) (.spT (.lf 14686766 14686766) (.lf 15949607 15979100))) (.lf 21110306 21110306)) (.spT (.spC (.spT (.lf 14684498 14684498) (.lf 15949607 15977846)) (.spT (.lf 14682254 14682254) (.lf 15949607 15977846))) (.lf 21103788 21103788))) (.spC (.spT (.lf 26248225 26248225) (.lf 28783066 28843435)) (.spT (.lf 26240120 26240120) (.lf 28769018 28829388)))) (.spT (.spC (.spT (.spC (.spT (.lf 14680032 14680032) (.lf 15941820 15971320)) (.spT (.lf 14677834 14677834) (.lf 15941820 15971320))) (.lf 21097403 21097403)) (.spT (.spC (.spT (.lf 14675658 14675658) (.lf 15941816 15971320)) (.spT (.lf 14673506 14673506) (.lf 15941816 15971320))) (.lf 21091149 21091149))) (.spC (.spT (.lf 26232181 26232181) (.lf 28769012 28829374)) (.spT (.lf 26224405 26224405) (.lf 28754971 28815333)))))) = true) :=
  ⟨c4_B0b_sub_207, c4_B0b_sub_208, c4_B0b_sub_209, c4_B0b_sub_210⟩

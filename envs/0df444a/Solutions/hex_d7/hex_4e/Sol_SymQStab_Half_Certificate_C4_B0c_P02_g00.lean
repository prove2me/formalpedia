-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:41:26.250295+00:00
-- url     : https://prove2.me/submissions/387b73ed-456e-48de-b806-cab363e5fd6e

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_37_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13815952 13815952) (.lf 18395107 18395107)) (.spT (.lf 13517670 13952742) (.lf 18338655 18338655))) (.spC (.spT (.lf 22974263 22974263) (.lf 24846791 25680290)) (.spT (.lf 22921625 22921625) (.lf 24810483 25631880)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 13464956 13901198) (.lf 18282930 18282930)) (.spT (.spC (.lf 13419001 13847778) (.lf 13419001 13847778)) (.lf 18227919 18227919))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22869705 22869705) (.lf 24744590 25582372)) (.spT (.lf 22818489 22818489) (.lf 24696308 25522020))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13377607 13799819) (.lf 13377607 13799819)) (.lf 18173609 18173609)) (.spT (.spC (.lf 13325605 13748054) (.lf 13312591 13709014)) (.lf 18119987 18119987))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22767963 22767963) (.lf 24648212 25485108)) (.spT (.lf 22718116 22718116) (.lf 24612177 25425049))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13256268 13675266) (.spT (.lf 12300370 12300370) (.lf 13249795 13655848))) (.lf 18067042 18067042)) (.spT (.spC (.lf 13174421 13593655) (.spT (.lf 12243563 12243563) (.lf 13193719 13593655))) (.lf 18014760 18014760))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22668935 22668935) (.lf 24558610 25375109)) (.spT (.lf 22620407 22620407) (.lf 24510644 25327143))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209300883810474423108237262848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12215408 12215408) (.lf 13165936 13569275)) (.spT (.lf 12187417 12187417) (.lf 13133808 13537147))) (.lf 17963131 17963131)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209300883810474423108237262848, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12159589 12159589) (.lf 13114553 13511754)) (.spT (.lf 12131921 12131921) (.lf 13088939 13486139))) (.lf 17912142 17912142)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22572522 22572522) (.lf 24462712 25278729)) (.spT (.lf 22525268 22525268) (.lf 24426913 25230997))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209320226623588257175032561664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12104413 12104413) (.lf 13059025 13453049)) (.spT (.lf 12077064 12077064) (.lf 13033543 13427568))) (.lf 17861782 17861782)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209320226623588257175032561664, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12049871 12049871) (.lf 13007963 13400133)) (.spT (.lf 12022834 12022834) (.lf 12982581 13374751))) (.lf 17812040 17812040)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p12 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22478633 22478633) (.lf 24390998 25182390)) (.spT (.lf 22432606 22432606) (.lf 24343498 25134891))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p13 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209339569436702091241827860480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11995951 11995951) (.lf 12957509 13348253)) (.spT (.lf 11969221 11969221) (.lf 12932201 13322945))) (.lf 17762906 17762906)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p14 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209339569436702091241827860480, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11942643 11942643) (.lf 12897848 13293274)) (.spT (.lf 11916215 11916215) (.lf 12879010 13268156))) (.lf 17714369 17714369)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p15 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22387177 22387177) (.lf 24302361 25104667)) (.spT (.lf 22342336 22342336) (.lf 24254941 25057247))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p16 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209358912249815925308623159296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11889935 11889935) (.lf 12851739 13243694)) (.spT (.lf 11863804 11863804) (.lf 12826712 13212410))) (.lf 17666418 17666418)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p17 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209358912249815925308623159296, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11837819 11837819) (.lf 12799803 13187549)) (.spT (.lf 11811979 11811979) (.lf 12781053 13162549))) (.lf 17619044 17619044)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_37_p18 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22298071 22298071) (.lf 24213388 25007699)) (.spT (.lf 22254374 22254374) (.lf 24166003 24960315))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_37 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13815952 13815952) (.lf 18395107 18395107)) (.spT (.lf 13517670 13952742) (.lf 18338655 18338655))) (.spC (.spT (.lf 22974263 22974263) (.lf 24846791 25680290)) (.spT (.lf 22921625 22921625) (.lf 24810483 25631880)))) (.spT (.spC (.spT (.lf 13464956 13901198) (.lf 18282930 18282930)) (.spT (.spC (.lf 13419001 13847778) (.lf 13419001 13847778)) (.lf 18227919 18227919))) (.spC (.spT (.lf 22869705 22869705) (.lf 24744590 25582372)) (.spT (.lf 22818489 22818489) (.lf 24696308 25522020))))) (.spC (.spT (.spC (.spT (.spC (.lf 13377607 13799819) (.lf 13377607 13799819)) (.lf 18173609 18173609)) (.spT (.spC (.lf 13325605 13748054) (.lf 13312591 13709014)) (.lf 18119987 18119987))) (.spC (.spT (.lf 22767963 22767963) (.lf 24648212 25485108)) (.spT (.lf 22718116 22718116) (.lf 24612177 25425049)))) (.spT (.spC (.spT (.spC (.lf 13256268 13675266) (.spT (.lf 12300370 12300370) (.lf 13249795 13655848))) (.lf 18067042 18067042)) (.spT (.spC (.lf 13174421 13593655) (.spT (.lf 12243563 12243563) (.lf 13193719 13593655))) (.lf 18014760 18014760))) (.spC (.spT (.lf 22668935 22668935) (.lf 24558610 25375109)) (.spT (.lf 22620407 22620407) (.lf 24510644 25327143)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12215408 12215408) (.lf 13165936 13569275)) (.spT (.lf 12187417 12187417) (.lf 13133808 13537147))) (.lf 17963131 17963131)) (.spT (.spC (.spT (.lf 12159589 12159589) (.lf 13114553 13511754)) (.spT (.lf 12131921 12131921) (.lf 13088939 13486139))) (.lf 17912142 17912142))) (.spC (.spT (.lf 22572522 22572522) (.lf 24462712 25278729)) (.spT (.lf 22525268 22525268) (.lf 24426913 25230997)))) (.spT (.spC (.spT (.spC (.spT (.lf 12104413 12104413) (.lf 13059025 13453049)) (.spT (.lf 12077064 12077064) (.lf 13033543 13427568))) (.lf 17861782 17861782)) (.spT (.spC (.spT (.lf 12049871 12049871) (.lf 13007963 13400133)) (.spT (.lf 12022834 12022834) (.lf 12982581 13374751))) (.lf 17812040 17812040))) (.spC (.spT (.lf 22478633 22478633) (.lf 24390998 25182390)) (.spT (.lf 22432606 22432606) (.lf 24343498 25134891))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11995951 11995951) (.lf 12957509 13348253)) (.spT (.lf 11969221 11969221) (.lf 12932201 13322945))) (.lf 17762906 17762906)) (.spT (.spC (.spT (.lf 11942643 11942643) (.lf 12897848 13293274)) (.spT (.lf 11916215 11916215) (.lf 12879010 13268156))) (.lf 17714369 17714369))) (.spC (.spT (.lf 22387177 22387177) (.lf 24302361 25104667)) (.spT (.lf 22342336 22342336) (.lf 24254941 25057247)))) (.spT (.spC (.spT (.spC (.spT (.lf 11889935 11889935) (.lf 12851739 13243694)) (.spT (.lf 11863804 11863804) (.lf 12826712 13212410))) (.lf 17666418 17666418)) (.spT (.spC (.spT (.lf 11837819 11837819) (.lf 12799803 13187549)) (.spT (.lf 11811979 11811979) (.lf 12781053 13162549))) (.lf 17619044 17619044))) (.spC (.spT (.lf 22298071 22298071) (.lf 24213388 25007699)) (.spT (.lf 22254374 22254374) (.lf 24166003 24960315))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) c4_B0c_sub_37_p0 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_37_p1 c4_B0c_sub_37_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_37_p3 c4_B0c_sub_37_p4) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_37_p5 c4_B0c_sub_37_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209300883810474423108237262848, 0, true⟩) (by decide +kernel) c4_B0c_sub_37_p7 c4_B0c_sub_37_p8) c4_B0c_sub_37_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209320226623588257175032561664, 0, true⟩) (by decide +kernel) c4_B0c_sub_37_p10 c4_B0c_sub_37_p11) c4_B0c_sub_37_p12)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209339569436702091241827860480, 0, true⟩) (by decide +kernel) c4_B0c_sub_37_p13 c4_B0c_sub_37_p14) c4_B0c_sub_37_p15) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209358912249815925308623159296, 0, true⟩) (by decide +kernel) c4_B0c_sub_37_p16 c4_B0c_sub_37_p17) c4_B0c_sub_37_p18))))

private theorem c4_B0c_sub_38_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11786283 11786283) (.lf 12755985 13136310)) (.spT (.lf 11760730 11760730) (.lf 12731108 13111432))) (.lf 17572236 17572236)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11735318 11735318) (.lf 12706248 13087414)) (.spT (.lf 11710047 11710047) (.lf 12681443 13062609))) (.lf 17525986 17525986)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22211235 22211235) (.lf 24126556 24923581)) (.spT (.lf 22168643 22168643) (.lf 24103018 24888274))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11684915 11684915) (.lf 12655385 13036339)) (.spT (.lf 11659921 11659921) (.lf 12630667 13011621))) (.lf 17480284 17480284)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11635064 11635064) (.lf 12607711 12986060)) (.spT (.lf 11610343 11610343) (.lf 12583123 12955325))) (.lf 17435120 17435120)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22126590 22126590) (.lf 24058840 24842793)) (.spT (.lf 22085066 22085066) (.lf 24011873 24795826))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11585756 11585756) (.lf 12556951 12936375)) (.spT (.lf 11561303 11561303) (.lf 12538611 12911921))) (.lf 17390486 17390486)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11536983 11536983) (.lf 12508133 12887761)) (.spT (.lf 11512794 11512794) (.lf 12495942 12863379))) (.lf 17346372 17346372)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22044064 22044064) (.lf 23976389 24762464)) (.spT (.lf 22003573 22003573) (.lf 23941319 24715704))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11488735 11488735) (.lf 12465438 12837623)) (.spT (.lf 11464806 11464806) (.lf 12441127 12813313))) (.lf 17302772 17302772)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11441004 11441004) (.lf 12422956 12789343)) (.spT (.lf 11417330 11417330) (.lf 12404784 12771172))) (.lf 17259675 17259675)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_38_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21963585 21963585) (.lf 23911796 24684919)) (.spT (.lf 21924093 21924093) (.lf 23865093 24638216))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_38 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11786283 11786283) (.lf 12755985 13136310)) (.spT (.lf 11760730 11760730) (.lf 12731108 13111432))) (.lf 17572236 17572236)) (.spT (.spC (.spT (.lf 11735318 11735318) (.lf 12706248 13087414)) (.spT (.lf 11710047 11710047) (.lf 12681443 13062609))) (.lf 17525986 17525986))) (.spC (.spT (.lf 22211235 22211235) (.lf 24126556 24923581)) (.spT (.lf 22168643 22168643) (.lf 24103018 24888274)))) (.spT (.spC (.spT (.spC (.spT (.lf 11684915 11684915) (.lf 12655385 13036339)) (.spT (.lf 11659921 11659921) (.lf 12630667 13011621))) (.lf 17480284 17480284)) (.spT (.spC (.spT (.lf 11635064 11635064) (.lf 12607711 12986060)) (.spT (.lf 11610343 11610343) (.lf 12583123 12955325))) (.lf 17435120 17435120))) (.spC (.spT (.lf 22126590 22126590) (.lf 24058840 24842793)) (.spT (.lf 22085066 22085066) (.lf 24011873 24795826))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11585756 11585756) (.lf 12556951 12936375)) (.spT (.lf 11561303 11561303) (.lf 12538611 12911921))) (.lf 17390486 17390486)) (.spT (.spC (.spT (.lf 11536983 11536983) (.lf 12508133 12887761)) (.spT (.lf 11512794 11512794) (.lf 12495942 12863379))) (.lf 17346372 17346372))) (.spC (.spT (.lf 22044064 22044064) (.lf 23976389 24762464)) (.spT (.lf 22003573 22003573) (.lf 23941319 24715704)))) (.spT (.spC (.spT (.spC (.spT (.lf 11488735 11488735) (.lf 12465438 12837623)) (.spT (.lf 11464806 11464806) (.lf 12441127 12813313))) (.lf 17302772 17302772)) (.spT (.spC (.spT (.lf 11441004 11441004) (.lf 12422956 12789343)) (.spT (.lf 11417330 11417330) (.lf 12404784 12771172))) (.lf 17259675 17259675))) (.spC (.spT (.lf 21963585 21963585) (.lf 23911796 24684919)) (.spT (.lf 21924093 21924093) (.lf 23865093 24638216)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩) (by decide +kernel) c4_B0c_sub_38_p0 c4_B0c_sub_38_p1) c4_B0c_sub_38_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩) (by decide +kernel) c4_B0c_sub_38_p3 c4_B0c_sub_38_p4) c4_B0c_sub_38_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩) (by decide +kernel) c4_B0c_sub_38_p6 c4_B0c_sub_38_p7) c4_B0c_sub_38_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩) (by decide +kernel) c4_B0c_sub_38_p9 c4_B0c_sub_38_p10) c4_B0c_sub_38_p11)))

private theorem c4_B0c_sub_39_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11393782 11393782) (.lf 12375160 12740993)) (.spT (.lf 11370360 11370360) (.lf 12357041 12716834))) (.lf 17217074 17217074)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11347061 11347061) (.lf 12332918 12698971)) (.spT (.lf 11323886 11323886) (.lf 12308830 12668862))) (.lf 17174960 17174960)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21885088 21885088) (.lf 23831406 24603442)) (.spT (.lf 21846562 21846562) (.lf 23796531 24568567))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11300832 11300832) (.lf 12280337 12648830)) (.spT (.lf 11277900 11277900) (.lf 12262366 12624869))) (.lf 17133327 17133327)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11255088 11255088) (.lf 12245766 12599915)) (.spT (.lf 11232396 11232396) (.lf 12221918 12582029))) (.lf 17092165 17092165)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21808507 21808507) (.lf 23764255 24526585)) (.spT (.lf 21770916 21770916) (.lf 23717886 24491808))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11209822 11209822) (.lf 12200958 12560822)) (.spT (.lf 11187365 11187365) (.lf 12177198 12537062))) (.lf 17051469 17051469)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11165025 11165025) (.lf 12153452 12512378)) (.spT (.lf 11142800 11142800) (.lf 12135675 12494601))) (.lf 17011229 17011229)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21733781 21733781) (.lf 23683368 24458917)) (.spT (.lf 21697095 21697095) (.lf 23660262 24424259))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11120690 11120690) (.lf 12111990 12468370)) (.spT (.lf 11098694 11098694) (.lf 12088357 12444737))) (.lf 16971440 16971440)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11076811 11076811) (.lf 12070646 12426084)) (.spT (.lf 11055040 11055040) (.lf 12047071 12408403))) (.lf 16932094 16932094)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_39_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21660850 21660850) (.lf 23628187 24379958)) (.spT (.lf 21625041 21625041) (.lf 23593609 24345380))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_39 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11393782 11393782) (.lf 12375160 12740993)) (.spT (.lf 11370360 11370360) (.lf 12357041 12716834))) (.lf 17217074 17217074)) (.spT (.spC (.spT (.lf 11347061 11347061) (.lf 12332918 12698971)) (.spT (.lf 11323886 11323886) (.lf 12308830 12668862))) (.lf 17174960 17174960))) (.spC (.spT (.lf 21885088 21885088) (.lf 23831406 24603442)) (.spT (.lf 21846562 21846562) (.lf 23796531 24568567)))) (.spT (.spC (.spT (.spC (.spT (.lf 11300832 11300832) (.lf 12280337 12648830)) (.spT (.lf 11277900 11277900) (.lf 12262366 12624869))) (.lf 17133327 17133327)) (.spT (.spC (.spT (.lf 11255088 11255088) (.lf 12245766 12599915)) (.spT (.lf 11232396 11232396) (.lf 12221918 12582029))) (.lf 17092165 17092165))) (.spC (.spT (.lf 21808507 21808507) (.lf 23764255 24526585)) (.spT (.lf 21770916 21770916) (.lf 23717886 24491808))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11209822 11209822) (.lf 12200958 12560822)) (.spT (.lf 11187365 11187365) (.lf 12177198 12537062))) (.lf 17051469 17051469)) (.spT (.spC (.spT (.lf 11165025 11165025) (.lf 12153452 12512378)) (.spT (.lf 11142800 11142800) (.lf 12135675 12494601))) (.lf 17011229 17011229))) (.spC (.spT (.lf 21733781 21733781) (.lf 23683368 24458917)) (.spT (.lf 21697095 21697095) (.lf 23660262 24424259)))) (.spT (.spC (.spT (.spC (.spT (.lf 11120690 11120690) (.lf 12111990 12468370)) (.spT (.lf 11098694 11098694) (.lf 12088357 12444737))) (.lf 16971440 16971440)) (.spT (.spC (.spT (.lf 11076811 11076811) (.lf 12070646 12426084)) (.spT (.lf 11055040 11055040) (.lf 12047071 12408403))) (.lf 16932094 16932094))) (.spC (.spT (.lf 21660850 21660850) (.lf 23628187 24379958)) (.spT (.lf 21625041 21625041) (.lf 23593609 24345380)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩) (by decide +kernel) c4_B0c_sub_39_p0 c4_B0c_sub_39_p1) c4_B0c_sub_39_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩) (by decide +kernel) c4_B0c_sub_39_p3 c4_B0c_sub_39_p4) c4_B0c_sub_39_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩) (by decide +kernel) c4_B0c_sub_39_p6 c4_B0c_sub_39_p7) c4_B0c_sub_39_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩) (by decide +kernel) c4_B0c_sub_39_p9 c4_B0c_sub_39_p10) c4_B0c_sub_39_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13815952 13815952) (.lf 18395107 18395107)) (.spT (.lf 13517670 13952742) (.lf 18338655 18338655))) (.spC (.spT (.lf 22974263 22974263) (.lf 24846791 25680290)) (.spT (.lf 22921625 22921625) (.lf 24810483 25631880)))) (.spT (.spC (.spT (.lf 13464956 13901198) (.lf 18282930 18282930)) (.spT (.spC (.lf 13419001 13847778) (.lf 13419001 13847778)) (.lf 18227919 18227919))) (.spC (.spT (.lf 22869705 22869705) (.lf 24744590 25582372)) (.spT (.lf 22818489 22818489) (.lf 24696308 25522020))))) (.spC (.spT (.spC (.spT (.spC (.lf 13377607 13799819) (.lf 13377607 13799819)) (.lf 18173609 18173609)) (.spT (.spC (.lf 13325605 13748054) (.lf 13312591 13709014)) (.lf 18119987 18119987))) (.spC (.spT (.lf 22767963 22767963) (.lf 24648212 25485108)) (.spT (.lf 22718116 22718116) (.lf 24612177 25425049)))) (.spT (.spC (.spT (.spC (.lf 13256268 13675266) (.spT (.lf 12300370 12300370) (.lf 13249795 13655848))) (.lf 18067042 18067042)) (.spT (.spC (.lf 13174421 13593655) (.spT (.lf 12243563 12243563) (.lf 13193719 13593655))) (.lf 18014760 18014760))) (.spC (.spT (.lf 22668935 22668935) (.lf 24558610 25375109)) (.spT (.lf 22620407 22620407) (.lf 24510644 25327143)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12215408 12215408) (.lf 13165936 13569275)) (.spT (.lf 12187417 12187417) (.lf 13133808 13537147))) (.lf 17963131 17963131)) (.spT (.spC (.spT (.lf 12159589 12159589) (.lf 13114553 13511754)) (.spT (.lf 12131921 12131921) (.lf 13088939 13486139))) (.lf 17912142 17912142))) (.spC (.spT (.lf 22572522 22572522) (.lf 24462712 25278729)) (.spT (.lf 22525268 22525268) (.lf 24426913 25230997)))) (.spT (.spC (.spT (.spC (.spT (.lf 12104413 12104413) (.lf 13059025 13453049)) (.spT (.lf 12077064 12077064) (.lf 13033543 13427568))) (.lf 17861782 17861782)) (.spT (.spC (.spT (.lf 12049871 12049871) (.lf 13007963 13400133)) (.spT (.lf 12022834 12022834) (.lf 12982581 13374751))) (.lf 17812040 17812040))) (.spC (.spT (.lf 22478633 22478633) (.lf 24390998 25182390)) (.spT (.lf 22432606 22432606) (.lf 24343498 25134891))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11995951 11995951) (.lf 12957509 13348253)) (.spT (.lf 11969221 11969221) (.lf 12932201 13322945))) (.lf 17762906 17762906)) (.spT (.spC (.spT (.lf 11942643 11942643) (.lf 12897848 13293274)) (.spT (.lf 11916215 11916215) (.lf 12879010 13268156))) (.lf 17714369 17714369))) (.spC (.spT (.lf 22387177 22387177) (.lf 24302361 25104667)) (.spT (.lf 22342336 22342336) (.lf 24254941 25057247)))) (.spT (.spC (.spT (.spC (.spT (.lf 11889935 11889935) (.lf 12851739 13243694)) (.spT (.lf 11863804 11863804) (.lf 12826712 13212410))) (.lf 17666418 17666418)) (.spT (.spC (.spT (.lf 11837819 11837819) (.lf 12799803 13187549)) (.spT (.lf 11811979 11811979) (.lf 12781053 13162549))) (.lf 17619044 17619044))) (.spC (.spT (.lf 22298071 22298071) (.lf 24213388 25007699)) (.spT (.lf 22254374 22254374) (.lf 24166003 24960315))))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11786283 11786283) (.lf 12755985 13136310)) (.spT (.lf 11760730 11760730) (.lf 12731108 13111432))) (.lf 17572236 17572236)) (.spT (.spC (.spT (.lf 11735318 11735318) (.lf 12706248 13087414)) (.spT (.lf 11710047 11710047) (.lf 12681443 13062609))) (.lf 17525986 17525986))) (.spC (.spT (.lf 22211235 22211235) (.lf 24126556 24923581)) (.spT (.lf 22168643 22168643) (.lf 24103018 24888274)))) (.spT (.spC (.spT (.spC (.spT (.lf 11684915 11684915) (.lf 12655385 13036339)) (.spT (.lf 11659921 11659921) (.lf 12630667 13011621))) (.lf 17480284 17480284)) (.spT (.spC (.spT (.lf 11635064 11635064) (.lf 12607711 12986060)) (.spT (.lf 11610343 11610343) (.lf 12583123 12955325))) (.lf 17435120 17435120))) (.spC (.spT (.lf 22126590 22126590) (.lf 24058840 24842793)) (.spT (.lf 22085066 22085066) (.lf 24011873 24795826))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11585756 11585756) (.lf 12556951 12936375)) (.spT (.lf 11561303 11561303) (.lf 12538611 12911921))) (.lf 17390486 17390486)) (.spT (.spC (.spT (.lf 11536983 11536983) (.lf 12508133 12887761)) (.spT (.lf 11512794 11512794) (.lf 12495942 12863379))) (.lf 17346372 17346372))) (.spC (.spT (.lf 22044064 22044064) (.lf 23976389 24762464)) (.spT (.lf 22003573 22003573) (.lf 23941319 24715704)))) (.spT (.spC (.spT (.spC (.spT (.lf 11488735 11488735) (.lf 12465438 12837623)) (.spT (.lf 11464806 11464806) (.lf 12441127 12813313))) (.lf 17302772 17302772)) (.spT (.spC (.spT (.lf 11441004 11441004) (.lf 12422956 12789343)) (.spT (.lf 11417330 11417330) (.lf 12404784 12771172))) (.lf 17259675 17259675))) (.spC (.spT (.lf 21963585 21963585) (.lf 23911796 24684919)) (.spT (.lf 21924093 21924093) (.lf 23865093 24638216)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11393782 11393782) (.lf 12375160 12740993)) (.spT (.lf 11370360 11370360) (.lf 12357041 12716834))) (.lf 17217074 17217074)) (.spT (.spC (.spT (.lf 11347061 11347061) (.lf 12332918 12698971)) (.spT (.lf 11323886 11323886) (.lf 12308830 12668862))) (.lf 17174960 17174960))) (.spC (.spT (.lf 21885088 21885088) (.lf 23831406 24603442)) (.spT (.lf 21846562 21846562) (.lf 23796531 24568567)))) (.spT (.spC (.spT (.spC (.spT (.lf 11300832 11300832) (.lf 12280337 12648830)) (.spT (.lf 11277900 11277900) (.lf 12262366 12624869))) (.lf 17133327 17133327)) (.spT (.spC (.spT (.lf 11255088 11255088) (.lf 12245766 12599915)) (.spT (.lf 11232396 11232396) (.lf 12221918 12582029))) (.lf 17092165 17092165))) (.spC (.spT (.lf 21808507 21808507) (.lf 23764255 24526585)) (.spT (.lf 21770916 21770916) (.lf 23717886 24491808))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11209822 11209822) (.lf 12200958 12560822)) (.spT (.lf 11187365 11187365) (.lf 12177198 12537062))) (.lf 17051469 17051469)) (.spT (.spC (.spT (.lf 11165025 11165025) (.lf 12153452 12512378)) (.spT (.lf 11142800 11142800) (.lf 12135675 12494601))) (.lf 17011229 17011229))) (.spC (.spT (.lf 21733781 21733781) (.lf 23683368 24458917)) (.spT (.lf 21697095 21697095) (.lf 23660262 24424259)))) (.spT (.spC (.spT (.spC (.spT (.lf 11120690 11120690) (.lf 12111990 12468370)) (.spT (.lf 11098694 11098694) (.lf 12088357 12444737))) (.lf 16971440 16971440)) (.spT (.spC (.spT (.lf 11076811 11076811) (.lf 12070646 12426084)) (.spT (.lf 11055040 11055040) (.lf 12047071 12408403))) (.lf 16932094 16932094))) (.spC (.spT (.lf 21660850 21660850) (.lf 23628187 24379958)) (.spT (.lf 21625041 21625041) (.lf 23593609 24345380)))))) = true) :=
  ⟨c4_B0c_sub_37, c4_B0c_sub_38, c4_B0c_sub_39⟩

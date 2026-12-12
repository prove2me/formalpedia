-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P09_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:39:40.331551+00:00
-- url     : https://prove2.me/submissions/41282b87-17e2-4db4-9e99-6255e824e4e2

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

private theorem c4_B0a_sub_136_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13821141 13821141) (.lf 16279865 16279865)) (.spT (.lf 13806851 13806851) (.lf 16265683 16265683))) (.spC (.spT (.lf 18738589 18738589) (.lf 19889994 20038501)) (.spT (.lf 18724515 18724515) (.lf 19880282 20028789)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13792609 13792609) (.lf 16251552 16251552)) (.spT (.lf 13778416 13778416) (.lf 16237472 16237472))) (.spC (.spT (.lf 18710495 18710495) (.lf 19860873 20015453)) (.spT (.lf 18696528 18696528) (.lf 19851175 20005756)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24878489 24878489) (.lf 29796044 29796044)) (.spT (.lf 24851002 24851002) (.lf 29768999 29768999))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13764271 13764271) (.lf 16223443 16223443)) (.spT (.lf 13750174 13750174) (.lf 16209464 16209464))) (.spC (.spT (.lf 18682614 18682614) (.lf 19830534 19985237)) (.spT (.lf 18668754 18668754) (.lf 19820856 19975558)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13736124 13736124) (.lf 16195535 16195535)) (.spT (.lf 13722121 13722121) (.lf 16181656 16181656))) (.spC (.spT (.lf 18654946 18654946) (.lf 19811206 19964663)) (.spT (.lf 18641190 18641190) (.lf 19791878 19945335)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24823754 24823754) (.lf 29742215 29742215)) (.spT (.lf 24796742 24796742) (.lf 29715687 29715687))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13708166 13708166) (.lf 16167826 16167826)) (.spT (.lf 13694258 13694258) (.lf 16154046 16154046))) (.spC (.spT (.lf 18627487 18627487) (.lf 19782247 19935795)) (.spT (.lf 18613835 18613835) (.lf 19762948 19916496)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13680396 13680396) (.lf 16140316 16140316)) (.spT (.lf 13666580 13666580) (.lf 16126634 16126634))) (.spC (.spT (.lf 18600236 18600236) (.lf 19753312 19906824)) (.spT (.lf 18586687 18586687) (.lf 19743676 19897189)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24769965 24769965) (.lf 29689414 29689414)) (.spT (.lf 24743421 24743421) (.lf 29663394 29663394))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13652811 13652811) (.lf 16113001 16113001)) (.spT (.lf 13639088 13639088) (.lf 16099416 16099416))) (.spC (.spT (.lf 18573190 18573190) (.lf 19720794 19878145)) (.spT (.lf 18559744 18559744) (.lf 19711160 19868511)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13625411 13625411) (.lf 16085880 16085880)) (.spT (.lf 13611779 13611779) (.lf 16072391 16072391))) (.spC (.spT (.lf 18546349 18546349) (.lf 19696645 19849180)) (.spT (.lf 18533004 18533004) (.lf 19687037 19839571)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_136_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24717107 24717107) (.lf 29637624 29637624)) (.spT (.lf 24691021 24691021) (.lf 29612101 29612101))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_136 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13821141 13821141) (.lf 16279865 16279865)) (.spT (.lf 13806851 13806851) (.lf 16265683 16265683))) (.spC (.spT (.lf 18738589 18738589) (.lf 19889994 20038501)) (.spT (.lf 18724515 18724515) (.lf 19880282 20028789)))) (.spT (.spC (.spT (.lf 13792609 13792609) (.lf 16251552 16251552)) (.spT (.lf 13778416 13778416) (.lf 16237472 16237472))) (.spC (.spT (.lf 18710495 18710495) (.lf 19860873 20015453)) (.spT (.lf 18696528 18696528) (.lf 19851175 20005756))))) (.spC (.spT (.lf 24878489 24878489) (.lf 29796044 29796044)) (.spT (.lf 24851002 24851002) (.lf 29768999 29768999)))) (.spT (.spC (.spT (.spC (.spT (.lf 13764271 13764271) (.lf 16223443 16223443)) (.spT (.lf 13750174 13750174) (.lf 16209464 16209464))) (.spC (.spT (.lf 18682614 18682614) (.lf 19830534 19985237)) (.spT (.lf 18668754 18668754) (.lf 19820856 19975558)))) (.spT (.spC (.spT (.lf 13736124 13736124) (.lf 16195535 16195535)) (.spT (.lf 13722121 13722121) (.lf 16181656 16181656))) (.spC (.spT (.lf 18654946 18654946) (.lf 19811206 19964663)) (.spT (.lf 18641190 18641190) (.lf 19791878 19945335))))) (.spC (.spT (.lf 24823754 24823754) (.lf 29742215 29742215)) (.spT (.lf 24796742 24796742) (.lf 29715687 29715687))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13708166 13708166) (.lf 16167826 16167826)) (.spT (.lf 13694258 13694258) (.lf 16154046 16154046))) (.spC (.spT (.lf 18627487 18627487) (.lf 19782247 19935795)) (.spT (.lf 18613835 18613835) (.lf 19762948 19916496)))) (.spT (.spC (.spT (.lf 13680396 13680396) (.lf 16140316 16140316)) (.spT (.lf 13666580 13666580) (.lf 16126634 16126634))) (.spC (.spT (.lf 18600236 18600236) (.lf 19753312 19906824)) (.spT (.lf 18586687 18586687) (.lf 19743676 19897189))))) (.spC (.spT (.lf 24769965 24769965) (.lf 29689414 29689414)) (.spT (.lf 24743421 24743421) (.lf 29663394 29663394)))) (.spT (.spC (.spT (.spC (.spT (.lf 13652811 13652811) (.lf 16113001 16113001)) (.spT (.lf 13639088 13639088) (.lf 16099416 16099416))) (.spC (.spT (.lf 18573190 18573190) (.lf 19720794 19878145)) (.spT (.lf 18559744 18559744) (.lf 19711160 19868511)))) (.spT (.spC (.spT (.lf 13625411 13625411) (.lf 16085880 16085880)) (.spT (.lf 13611779 13611779) (.lf 16072391 16072391))) (.spC (.spT (.lf 18546349 18546349) (.lf 19696645 19849180)) (.spT (.lf 18533004 18533004) (.lf 19687037 19839571))))) (.spC (.spT (.lf 24717107 24717107) (.lf 29637624 29637624)) (.spT (.lf 24691021 24691021) (.lf 29612101 29612101)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩) (by decide +kernel) c4_B0a_sub_136_p0 c4_B0a_sub_136_p1) c4_B0a_sub_136_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩) (by decide +kernel) c4_B0a_sub_136_p3 c4_B0a_sub_136_p4) c4_B0a_sub_136_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩) (by decide +kernel) c4_B0a_sub_136_p6 c4_B0a_sub_136_p7) c4_B0a_sub_136_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩) (by decide +kernel) c4_B0a_sub_136_p9 c4_B0a_sub_136_p10) c4_B0a_sub_136_p11)))

private theorem c4_B0a_sub_137_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13598192 13598192) (.lf 16058951 16058951)) (.spT (.lf 13584651 13584651) (.lf 16045558 16045558))) (.spC (.spT (.lf 18519709 18519709) (.lf 19669970 19822373)) (.spT (.lf 18506464 18506464) (.lf 19660366 19812768)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13571155 13571155) (.lf 16032212 16032212)) (.spT (.lf 13557703 13557703) (.lf 16018914 16018914))) (.spC (.spT (.lf 18493269 18493269) (.lf 19650803 19803171)) (.spT (.lf 18480124 18480124) (.lf 19631622 19783990)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24665160 24665160) (.lf 29586824 29586824)) (.spT (.lf 24639524 24639524) (.lf 29561791 29561791))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13544296 13544296) (.lf 16005662 16005662)) (.spT (.lf 13530933 13530933) (.lf 15992457 15992457))) (.spC (.spT (.lf 18467028 18467028) (.lf 19622037 19774486)) (.spT (.lf 18453981 18453981) (.lf 19602893 19755343)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13517615 13517615) (.lf 15979299 15979299)) (.spT (.lf 13504340 13504340) (.lf 15966187 15966187))) (.spC (.spT (.lf 18440983 18440983) (.lf 19593331 19745757)) (.spT (.lf 18428033 18428033) (.lf 19583768 19736195)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24614109 24614109) (.lf 29536998 29536998)) (.spT (.lf 24588915 24588915) (.lf 29512445 29512445))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13491109 13491109) (.lf 15953120 15953120)) (.spT (.lf 13477921 13477921) (.lf 15940100 15940100))) (.spC (.spT (.lf 18415132 18415132) (.lf 19564583 19717102)) (.spT (.lf 18402279 18402279) (.lf 19555034 19707554)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13464777 13464777) (.lf 15927126 15927126)) (.spT (.lf 13451676 13451676) (.lf 15914197 15914197))) (.spC (.spT (.lf 18389475 18389475) (.lf 19545486 19697971)) (.spT (.lf 18376717 18376717) (.lf 19526417 19678902)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24563938 24563938) (.lf 29488128 29488128)) (.spT (.lf 24539176 24539176) (.lf 29464046 29464046))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13438617 13438617) (.lf 15901313 15901313)) (.spT (.lf 13425602 13425602) (.lf 15888474 15888474))) (.spC (.spT (.lf 18364008 18364008) (.lf 19521649 19679002)) (.spT (.lf 18351346 18351346) (.lf 19502575 19659929)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13412629 13412629) (.lf 15875680 15875680)) (.spT (.lf 13399698 13399698) (.lf 15862930 15862930))) (.spC (.spT (.lf 18338731 18338731) (.lf 19493053 19650364)) (.spT (.lf 18326162 18326162) (.lf 19483530 19640841)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_137_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24514629 24514629) (.lf 29440196 29440196)) (.spT (.lf 24490294 24490294) (.lf 29416576 29416576))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_137 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13598192 13598192) (.lf 16058951 16058951)) (.spT (.lf 13584651 13584651) (.lf 16045558 16045558))) (.spC (.spT (.lf 18519709 18519709) (.lf 19669970 19822373)) (.spT (.lf 18506464 18506464) (.lf 19660366 19812768)))) (.spT (.spC (.spT (.lf 13571155 13571155) (.lf 16032212 16032212)) (.spT (.lf 13557703 13557703) (.lf 16018914 16018914))) (.spC (.spT (.lf 18493269 18493269) (.lf 19650803 19803171)) (.spT (.lf 18480124 18480124) (.lf 19631622 19783990))))) (.spC (.spT (.lf 24665160 24665160) (.lf 29586824 29586824)) (.spT (.lf 24639524 24639524) (.lf 29561791 29561791)))) (.spT (.spC (.spT (.spC (.spT (.lf 13544296 13544296) (.lf 16005662 16005662)) (.spT (.lf 13530933 13530933) (.lf 15992457 15992457))) (.spC (.spT (.lf 18467028 18467028) (.lf 19622037 19774486)) (.spT (.lf 18453981 18453981) (.lf 19602893 19755343)))) (.spT (.spC (.spT (.lf 13517615 13517615) (.lf 15979299 15979299)) (.spT (.lf 13504340 13504340) (.lf 15966187 15966187))) (.spC (.spT (.lf 18440983 18440983) (.lf 19593331 19745757)) (.spT (.lf 18428033 18428033) (.lf 19583768 19736195))))) (.spC (.spT (.lf 24614109 24614109) (.lf 29536998 29536998)) (.spT (.lf 24588915 24588915) (.lf 29512445 29512445))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13491109 13491109) (.lf 15953120 15953120)) (.spT (.lf 13477921 13477921) (.lf 15940100 15940100))) (.spC (.spT (.lf 18415132 18415132) (.lf 19564583 19717102)) (.spT (.lf 18402279 18402279) (.lf 19555034 19707554)))) (.spT (.spC (.spT (.lf 13464777 13464777) (.lf 15927126 15927126)) (.spT (.lf 13451676 13451676) (.lf 15914197 15914197))) (.spC (.spT (.lf 18389475 18389475) (.lf 19545486 19697971)) (.spT (.lf 18376717 18376717) (.lf 19526417 19678902))))) (.spC (.spT (.lf 24563938 24563938) (.lf 29488128 29488128)) (.spT (.lf 24539176 24539176) (.lf 29464046 29464046)))) (.spT (.spC (.spT (.spC (.spT (.lf 13438617 13438617) (.lf 15901313 15901313)) (.spT (.lf 13425602 13425602) (.lf 15888474 15888474))) (.spC (.spT (.lf 18364008 18364008) (.lf 19521649 19679002)) (.spT (.lf 18351346 18351346) (.lf 19502575 19659929)))) (.spT (.spC (.spT (.lf 13412629 13412629) (.lf 15875680 15875680)) (.spT (.lf 13399698 13399698) (.lf 15862930 15862930))) (.spC (.spT (.lf 18338731 18338731) (.lf 19493053 19650364)) (.spT (.lf 18326162 18326162) (.lf 19483530 19640841))))) (.spC (.spT (.lf 24514629 24514629) (.lf 29440196 29440196)) (.spT (.lf 24490294 24490294) (.lf 29416576 29416576)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩) (by decide +kernel) c4_B0a_sub_137_p0 c4_B0a_sub_137_p1) c4_B0a_sub_137_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩) (by decide +kernel) c4_B0a_sub_137_p3 c4_B0a_sub_137_p4) c4_B0a_sub_137_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩) (by decide +kernel) c4_B0a_sub_137_p6 c4_B0a_sub_137_p7) c4_B0a_sub_137_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩) (by decide +kernel) c4_B0a_sub_137_p9 c4_B0a_sub_137_p10) c4_B0a_sub_137_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13821141 13821141) (.lf 16279865 16279865)) (.spT (.lf 13806851 13806851) (.lf 16265683 16265683))) (.spC (.spT (.lf 18738589 18738589) (.lf 19889994 20038501)) (.spT (.lf 18724515 18724515) (.lf 19880282 20028789)))) (.spT (.spC (.spT (.lf 13792609 13792609) (.lf 16251552 16251552)) (.spT (.lf 13778416 13778416) (.lf 16237472 16237472))) (.spC (.spT (.lf 18710495 18710495) (.lf 19860873 20015453)) (.spT (.lf 18696528 18696528) (.lf 19851175 20005756))))) (.spC (.spT (.lf 24878489 24878489) (.lf 29796044 29796044)) (.spT (.lf 24851002 24851002) (.lf 29768999 29768999)))) (.spT (.spC (.spT (.spC (.spT (.lf 13764271 13764271) (.lf 16223443 16223443)) (.spT (.lf 13750174 13750174) (.lf 16209464 16209464))) (.spC (.spT (.lf 18682614 18682614) (.lf 19830534 19985237)) (.spT (.lf 18668754 18668754) (.lf 19820856 19975558)))) (.spT (.spC (.spT (.lf 13736124 13736124) (.lf 16195535 16195535)) (.spT (.lf 13722121 13722121) (.lf 16181656 16181656))) (.spC (.spT (.lf 18654946 18654946) (.lf 19811206 19964663)) (.spT (.lf 18641190 18641190) (.lf 19791878 19945335))))) (.spC (.spT (.lf 24823754 24823754) (.lf 29742215 29742215)) (.spT (.lf 24796742 24796742) (.lf 29715687 29715687))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13708166 13708166) (.lf 16167826 16167826)) (.spT (.lf 13694258 13694258) (.lf 16154046 16154046))) (.spC (.spT (.lf 18627487 18627487) (.lf 19782247 19935795)) (.spT (.lf 18613835 18613835) (.lf 19762948 19916496)))) (.spT (.spC (.spT (.lf 13680396 13680396) (.lf 16140316 16140316)) (.spT (.lf 13666580 13666580) (.lf 16126634 16126634))) (.spC (.spT (.lf 18600236 18600236) (.lf 19753312 19906824)) (.spT (.lf 18586687 18586687) (.lf 19743676 19897189))))) (.spC (.spT (.lf 24769965 24769965) (.lf 29689414 29689414)) (.spT (.lf 24743421 24743421) (.lf 29663394 29663394)))) (.spT (.spC (.spT (.spC (.spT (.lf 13652811 13652811) (.lf 16113001 16113001)) (.spT (.lf 13639088 13639088) (.lf 16099416 16099416))) (.spC (.spT (.lf 18573190 18573190) (.lf 19720794 19878145)) (.spT (.lf 18559744 18559744) (.lf 19711160 19868511)))) (.spT (.spC (.spT (.lf 13625411 13625411) (.lf 16085880 16085880)) (.spT (.lf 13611779 13611779) (.lf 16072391 16072391))) (.spC (.spT (.lf 18546349 18546349) (.lf 19696645 19849180)) (.spT (.lf 18533004 18533004) (.lf 19687037 19839571))))) (.spC (.spT (.lf 24717107 24717107) (.lf 29637624 29637624)) (.spT (.lf 24691021 24691021) (.lf 29612101 29612101)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13598192 13598192) (.lf 16058951 16058951)) (.spT (.lf 13584651 13584651) (.lf 16045558 16045558))) (.spC (.spT (.lf 18519709 18519709) (.lf 19669970 19822373)) (.spT (.lf 18506464 18506464) (.lf 19660366 19812768)))) (.spT (.spC (.spT (.lf 13571155 13571155) (.lf 16032212 16032212)) (.spT (.lf 13557703 13557703) (.lf 16018914 16018914))) (.spC (.spT (.lf 18493269 18493269) (.lf 19650803 19803171)) (.spT (.lf 18480124 18480124) (.lf 19631622 19783990))))) (.spC (.spT (.lf 24665160 24665160) (.lf 29586824 29586824)) (.spT (.lf 24639524 24639524) (.lf 29561791 29561791)))) (.spT (.spC (.spT (.spC (.spT (.lf 13544296 13544296) (.lf 16005662 16005662)) (.spT (.lf 13530933 13530933) (.lf 15992457 15992457))) (.spC (.spT (.lf 18467028 18467028) (.lf 19622037 19774486)) (.spT (.lf 18453981 18453981) (.lf 19602893 19755343)))) (.spT (.spC (.spT (.lf 13517615 13517615) (.lf 15979299 15979299)) (.spT (.lf 13504340 13504340) (.lf 15966187 15966187))) (.spC (.spT (.lf 18440983 18440983) (.lf 19593331 19745757)) (.spT (.lf 18428033 18428033) (.lf 19583768 19736195))))) (.spC (.spT (.lf 24614109 24614109) (.lf 29536998 29536998)) (.spT (.lf 24588915 24588915) (.lf 29512445 29512445))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13491109 13491109) (.lf 15953120 15953120)) (.spT (.lf 13477921 13477921) (.lf 15940100 15940100))) (.spC (.spT (.lf 18415132 18415132) (.lf 19564583 19717102)) (.spT (.lf 18402279 18402279) (.lf 19555034 19707554)))) (.spT (.spC (.spT (.lf 13464777 13464777) (.lf 15927126 15927126)) (.spT (.lf 13451676 13451676) (.lf 15914197 15914197))) (.spC (.spT (.lf 18389475 18389475) (.lf 19545486 19697971)) (.spT (.lf 18376717 18376717) (.lf 19526417 19678902))))) (.spC (.spT (.lf 24563938 24563938) (.lf 29488128 29488128)) (.spT (.lf 24539176 24539176) (.lf 29464046 29464046)))) (.spT (.spC (.spT (.spC (.spT (.lf 13438617 13438617) (.lf 15901313 15901313)) (.spT (.lf 13425602 13425602) (.lf 15888474 15888474))) (.spC (.spT (.lf 18364008 18364008) (.lf 19521649 19679002)) (.spT (.lf 18351346 18351346) (.lf 19502575 19659929)))) (.spT (.spC (.spT (.lf 13412629 13412629) (.lf 15875680 15875680)) (.spT (.lf 13399698 13399698) (.lf 15862930 15862930))) (.spC (.spT (.lf 18338731 18338731) (.lf 19493053 19650364)) (.spT (.lf 18326162 18326162) (.lf 19483530 19640841))))) (.spC (.spT (.lf 24514629 24514629) (.lf 29440196 29440196)) (.spT (.lf 24490294 24490294) (.lf 29416576 29416576)))))) = true) :=
  ⟨c4_B0a_sub_136, c4_B0a_sub_137⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:25.848915+00:00
-- url     : https://prove2.me/submissions/aa8aa117-fa7f-4e87-aeb3-1e108d458d14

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

private theorem c4_B2b_sub_84_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13639161 15145955) (.lf 19794515 19794515)) (.spT (.lf 13625842 15070089) (.lf 19775160 19775160))) (.spC (.spT (.lf 25059646 25059646) (.lf 25954395 28813015)) (.spT (.lf 25041745 25041745) (.lf 25941728 28800349)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_84_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13605892 15048994) (.lf 19755947 19755947)) (.spT (.lf 13592592 15028155) (.lf 19736876 19736876))) (.spC (.spT (.lf 25024001 25024001) (.lf 25929043 28776602)) (.spT (.lf 25006413 25006413) (.lf 25903746 28751305)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_84_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13523392 15009880) (.lf 19717945 19717945)) (.spT (.lf 13510172 14989072) (.lf 19699153 19699153))) (.spC (.spT (.lf 24988978 24988978) (.lf 25891135 28730048)) (.spT (.lf 24971697 24971697) (.lf 25891135 28717419)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_84_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13490392 14970462) (.lf 19680500 19680500)) (.spT (.lf 13477192 14949684) (.lf 19661983 19661983))) (.spC (.spT (.lf 24954568 24954568) (.lf 25878450 28691320)) (.spT (.lf 24937589 24937589) (.lf 25865838 28678709)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_84_p4 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13470617 14931405) (.lf 19643603 19643603)) (.spT (.lf 13457437 14910658) (.lf 19625358 19625358))) (.spC (.spT (.lf 24920760 24920760) (.lf 25846494 28644823)) (.spT (.lf 24904080 24904080) (.lf 25833862 28632190)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_84_p5 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13434645 14898243) (.lf 19607247 19607247)) (.spT (.lf 13421550 14869872) (.lf 19589269 19589269))) (.spC (.spT (.lf 24887547 24887547) (.lf 25821266 28614417)) (.spT (.lf 24871160 24871160) (.lf 25808652 28589188)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_84_p6 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13417771 14862065) (.lf 19571423 19571423)) (.spT (.lf 13404757 14833867) (.lf 19553707 19553707))) (.spC (.spT (.lf 24854919 24854919) (.lf 25808658 28580898)) (.spT (.lf 24838821 24838821) (.lf 25783454 28555694)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_84_p7 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 13385131 14805238) (.lf 19536122 19536122)) (.spT (.spC (.lf 13385131 14805238) (.lf 13385131 14805238)) (.lf 19518666 19518666))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_84_p8 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24822867 24822867) (.lf 25776428 28532062)) (.spT (.lf 24807054 24807054) (.lf 25776428 28532062))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_84 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13639161 15145955) (.lf 19794515 19794515)) (.spT (.lf 13625842 15070089) (.lf 19775160 19775160))) (.spC (.spT (.lf 25059646 25059646) (.lf 25954395 28813015)) (.spT (.lf 25041745 25041745) (.lf 25941728 28800349)))) (.spT (.spC (.spT (.lf 13605892 15048994) (.lf 19755947 19755947)) (.spT (.lf 13592592 15028155) (.lf 19736876 19736876))) (.spC (.spT (.lf 25024001 25024001) (.lf 25929043 28776602)) (.spT (.lf 25006413 25006413) (.lf 25903746 28751305))))) (.spC (.spT (.spC (.spT (.lf 13523392 15009880) (.lf 19717945 19717945)) (.spT (.lf 13510172 14989072) (.lf 19699153 19699153))) (.spC (.spT (.lf 24988978 24988978) (.lf 25891135 28730048)) (.spT (.lf 24971697 24971697) (.lf 25891135 28717419)))) (.spT (.spC (.spT (.lf 13490392 14970462) (.lf 19680500 19680500)) (.spT (.lf 13477192 14949684) (.lf 19661983 19661983))) (.spC (.spT (.lf 24954568 24954568) (.lf 25878450 28691320)) (.spT (.lf 24937589 24937589) (.lf 25865838 28678709)))))) (.spC (.spC (.spT (.spC (.spT (.lf 13470617 14931405) (.lf 19643603 19643603)) (.spT (.lf 13457437 14910658) (.lf 19625358 19625358))) (.spC (.spT (.lf 24920760 24920760) (.lf 25846494 28644823)) (.spT (.lf 24904080 24904080) (.lf 25833862 28632190)))) (.spT (.spC (.spT (.lf 13434645 14898243) (.lf 19607247 19607247)) (.spT (.lf 13421550 14869872) (.lf 19589269 19589269))) (.spC (.spT (.lf 24887547 24887547) (.lf 25821266 28614417)) (.spT (.lf 24871160 24871160) (.lf 25808652 28589188))))) (.spC (.spT (.spC (.spT (.lf 13417771 14862065) (.lf 19571423 19571423)) (.spT (.lf 13404757 14833867) (.lf 19553707 19553707))) (.spC (.spT (.lf 24854919 24854919) (.lf 25808658 28580898)) (.spT (.lf 24838821 24838821) (.lf 25783454 28555694)))) (.spT (.spC (.spT (.lf 13385131 14805238) (.lf 19536122 19536122)) (.spT (.spC (.lf 13385131 14805238) (.lf 13385131 14805238)) (.lf 19518666 19518666))) (.spC (.spT (.lf 24822867 24822867) (.lf 25776428 28532062)) (.spT (.lf 24807054 24807054) (.lf 25776428 28532062))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B2b_sub_84_p0 c4_B2b_sub_84_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B2b_sub_84_p2 c4_B2b_sub_84_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B2b_sub_84_p4 c4_B2b_sub_84_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B2b_sub_84_p6 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_84_p7 c4_B2b_sub_84_p8))))

private theorem c4_B2b_sub_85_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13372051 14782849) (.lf 13345934 14750203)) (.lf 19501338 19501338)) (.spT (.spC (.lf 13346086 14765058) (.lf 13333053 14725958)) (.lf 19484137 19484137))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24791383 24791383) (.lf 25751241 28496260)) (.spT (.lf 24775851 24775851) (.lf 25751241 28496260))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13320045 14721853) (.lf 13307024 14708832)) (.lf 19467062 19467062)) (.spT (.spC (.lf 13307088 14701463) (.lf 13294080 14688455)) (.lf 19450113 19450113))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24760459 24760459) (.lf 25726118 28475524)) (.spT (.lf 24745204 24745204) (.lf 25726118 28450327))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p4 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 13251911 14650073) (.lf 19433287 19433287)) (.spT (.spC (.spT (.lf 12798140 12798140) (.lf 13274619 14656905)) (.spT (.lf 12788741 12788741) (.lf 13261630 14650410))) (.lf 19416586 19416586))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p5 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24730086 24730086) (.lf 25713617 28426918)) (.spT (.lf 24715104 24715104) (.lf 25688457 28401758))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p6 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 13219636 14609055) (.lf 19400006 19400006)) (.spT (.spC (.spT (.lf 12760704 12760704) (.lf 13242276 14615858)) (.spT (.lf 12751411 12751411) (.lf 13229319 14609380))) (.lf 19383548 19383548))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p7 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24700257 24700257) (.lf 25701093 28403486)) (.spT (.lf 24685544 24685544) (.lf 25675969 28378363))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p8 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12742144 12742144) (.lf 13222954 14593730)) (.spT (.lf 12732904 12732904) (.lf 13216482 14587257))) (.lf 19367211 19367211)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p9 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12723690 12723690) (.lf 13216532 14574624)) (.spT (.lf 12714502 12714502) (.lf 13203600 14568158))) (.lf 19350994 19350994)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p10 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24670964 24670964) (.lf 25663603 28355428)) (.spT (.lf 24656516 24656516) (.lf 25663603 28342879))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p11 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12705339 12705339) (.lf 13197140 14558973)) (.spT (.lf 12696203 12696203) (.lf 13184215 14546048))) (.lf 19334896 19334896)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p12 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12687092 12687092) (.lf 13177821 14533446)) (.spT (.lf 12678007 12678007) (.lf 13171365 14526989))) (.lf 19318916 19318916)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p13 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24642199 24642199) (.lf 25651109 28332058)) (.spT (.lf 24628012 24628012) (.lf 25638578 28306996))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p14 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12668947 12668947) (.lf 13164946 14517696)) (.spT (.lf 12659913 12659913) (.lf 13158496 14504795))) (.lf 19303053 19303053)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p15 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12650904 12650904) (.lf 13152102 14498656)) (.spT (.lf 12641920 12641920) (.lf 13145658 14485768))) (.lf 19287307 19287307)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p16 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24613954 24613954) (.lf 25626047 28296376)) (.spT (.lf 24600025 24600025) (.lf 25613528 28271338))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p17 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13068620 14421986) (.spT (.lf 12624029 12624029) (.lf 13132431 14473035))) (.lf 19271676 19271676)) (.spT (.spC (.lf 13055870 14401848) (.spT (.lf 12606237 12606237) (.lf 13106869 14440098))) (.lf 19256160 19256160))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_85_p18 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24586223 24586223) (.lf 25613528 28260502)) (.spT (.lf 24572548 24572548) (.lf 25601027 28248001))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_85 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 13372051 14782849) (.lf 13345934 14750203)) (.lf 19501338 19501338)) (.spT (.spC (.lf 13346086 14765058) (.lf 13333053 14725958)) (.lf 19484137 19484137))) (.spC (.spT (.lf 24791383 24791383) (.lf 25751241 28496260)) (.spT (.lf 24775851 24775851) (.lf 25751241 28496260)))) (.spT (.spC (.spT (.spC (.lf 13320045 14721853) (.lf 13307024 14708832)) (.lf 19467062 19467062)) (.spT (.spC (.lf 13307088 14701463) (.lf 13294080 14688455)) (.lf 19450113 19450113))) (.spC (.spT (.lf 24760459 24760459) (.lf 25726118 28475524)) (.spT (.lf 24745204 24745204) (.lf 25726118 28450327))))) (.spC (.spT (.spC (.spT (.lf 13251911 14650073) (.lf 19433287 19433287)) (.spT (.spC (.spT (.lf 12798140 12798140) (.lf 13274619 14656905)) (.spT (.lf 12788741 12788741) (.lf 13261630 14650410))) (.lf 19416586 19416586))) (.spC (.spT (.lf 24730086 24730086) (.lf 25713617 28426918)) (.spT (.lf 24715104 24715104) (.lf 25688457 28401758)))) (.spT (.spC (.spT (.lf 13219636 14609055) (.lf 19400006 19400006)) (.spT (.spC (.spT (.lf 12760704 12760704) (.lf 13242276 14615858)) (.spT (.lf 12751411 12751411) (.lf 13229319 14609380))) (.lf 19383548 19383548))) (.spC (.spT (.lf 24700257 24700257) (.lf 25701093 28403486)) (.spT (.lf 24685544 24685544) (.lf 25675969 28378363)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12742144 12742144) (.lf 13222954 14593730)) (.spT (.lf 12732904 12732904) (.lf 13216482 14587257))) (.lf 19367211 19367211)) (.spT (.spC (.spT (.lf 12723690 12723690) (.lf 13216532 14574624)) (.spT (.lf 12714502 12714502) (.lf 13203600 14568158))) (.lf 19350994 19350994))) (.spC (.spT (.lf 24670964 24670964) (.lf 25663603 28355428)) (.spT (.lf 24656516 24656516) (.lf 25663603 28342879)))) (.spT (.spC (.spT (.spC (.spT (.lf 12705339 12705339) (.lf 13197140 14558973)) (.spT (.lf 12696203 12696203) (.lf 13184215 14546048))) (.lf 19334896 19334896)) (.spT (.spC (.spT (.lf 12687092 12687092) (.lf 13177821 14533446)) (.spT (.lf 12678007 12678007) (.lf 13171365 14526989))) (.lf 19318916 19318916))) (.spC (.spT (.lf 24642199 24642199) (.lf 25651109 28332058)) (.spT (.lf 24628012 24628012) (.lf 25638578 28306996))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12668947 12668947) (.lf 13164946 14517696)) (.spT (.lf 12659913 12659913) (.lf 13158496 14504795))) (.lf 19303053 19303053)) (.spT (.spC (.spT (.lf 12650904 12650904) (.lf 13152102 14498656)) (.spT (.lf 12641920 12641920) (.lf 13145658 14485768))) (.lf 19287307 19287307))) (.spC (.spT (.lf 24613954 24613954) (.lf 25626047 28296376)) (.spT (.lf 24600025 24600025) (.lf 25613528 28271338)))) (.spT (.spC (.spT (.spC (.lf 13068620 14421986) (.spT (.lf 12624029 12624029) (.lf 13132431 14473035))) (.lf 19271676 19271676)) (.spT (.spC (.lf 13055870 14401848) (.spT (.lf 12606237 12606237) (.lf 13106869 14440098))) (.lf 19256160 19256160))) (.spC (.spT (.lf 24586223 24586223) (.lf 25613528 28260502)) (.spT (.lf 24572548 24572548) (.lf 25601027 28248001))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_85_p0 c4_B2b_sub_85_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_85_p2 c4_B2b_sub_85_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_85_p4 c4_B2b_sub_85_p5) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_85_p6 c4_B2b_sub_85_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩) (by decide +kernel) c4_B2b_sub_85_p8 c4_B2b_sub_85_p9) c4_B2b_sub_85_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩) (by decide +kernel) c4_B2b_sub_85_p11 c4_B2b_sub_85_p12) c4_B2b_sub_85_p13)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩) (by decide +kernel) c4_B2b_sub_85_p14 c4_B2b_sub_85_p15) c4_B2b_sub_85_p16) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_85_p17 c4_B2b_sub_85_p18))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13639161 15145955) (.lf 19794515 19794515)) (.spT (.lf 13625842 15070089) (.lf 19775160 19775160))) (.spC (.spT (.lf 25059646 25059646) (.lf 25954395 28813015)) (.spT (.lf 25041745 25041745) (.lf 25941728 28800349)))) (.spT (.spC (.spT (.lf 13605892 15048994) (.lf 19755947 19755947)) (.spT (.lf 13592592 15028155) (.lf 19736876 19736876))) (.spC (.spT (.lf 25024001 25024001) (.lf 25929043 28776602)) (.spT (.lf 25006413 25006413) (.lf 25903746 28751305))))) (.spC (.spT (.spC (.spT (.lf 13523392 15009880) (.lf 19717945 19717945)) (.spT (.lf 13510172 14989072) (.lf 19699153 19699153))) (.spC (.spT (.lf 24988978 24988978) (.lf 25891135 28730048)) (.spT (.lf 24971697 24971697) (.lf 25891135 28717419)))) (.spT (.spC (.spT (.lf 13490392 14970462) (.lf 19680500 19680500)) (.spT (.lf 13477192 14949684) (.lf 19661983 19661983))) (.spC (.spT (.lf 24954568 24954568) (.lf 25878450 28691320)) (.spT (.lf 24937589 24937589) (.lf 25865838 28678709)))))) (.spC (.spC (.spT (.spC (.spT (.lf 13470617 14931405) (.lf 19643603 19643603)) (.spT (.lf 13457437 14910658) (.lf 19625358 19625358))) (.spC (.spT (.lf 24920760 24920760) (.lf 25846494 28644823)) (.spT (.lf 24904080 24904080) (.lf 25833862 28632190)))) (.spT (.spC (.spT (.lf 13434645 14898243) (.lf 19607247 19607247)) (.spT (.lf 13421550 14869872) (.lf 19589269 19589269))) (.spC (.spT (.lf 24887547 24887547) (.lf 25821266 28614417)) (.spT (.lf 24871160 24871160) (.lf 25808652 28589188))))) (.spC (.spT (.spC (.spT (.lf 13417771 14862065) (.lf 19571423 19571423)) (.spT (.lf 13404757 14833867) (.lf 19553707 19553707))) (.spC (.spT (.lf 24854919 24854919) (.lf 25808658 28580898)) (.spT (.lf 24838821 24838821) (.lf 25783454 28555694)))) (.spT (.spC (.spT (.lf 13385131 14805238) (.lf 19536122 19536122)) (.spT (.spC (.lf 13385131 14805238) (.lf 13385131 14805238)) (.lf 19518666 19518666))) (.spC (.spT (.lf 24822867 24822867) (.lf 25776428 28532062)) (.spT (.lf 24807054 24807054) (.lf 25776428 28532062))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 13372051 14782849) (.lf 13345934 14750203)) (.lf 19501338 19501338)) (.spT (.spC (.lf 13346086 14765058) (.lf 13333053 14725958)) (.lf 19484137 19484137))) (.spC (.spT (.lf 24791383 24791383) (.lf 25751241 28496260)) (.spT (.lf 24775851 24775851) (.lf 25751241 28496260)))) (.spT (.spC (.spT (.spC (.lf 13320045 14721853) (.lf 13307024 14708832)) (.lf 19467062 19467062)) (.spT (.spC (.lf 13307088 14701463) (.lf 13294080 14688455)) (.lf 19450113 19450113))) (.spC (.spT (.lf 24760459 24760459) (.lf 25726118 28475524)) (.spT (.lf 24745204 24745204) (.lf 25726118 28450327))))) (.spC (.spT (.spC (.spT (.lf 13251911 14650073) (.lf 19433287 19433287)) (.spT (.spC (.spT (.lf 12798140 12798140) (.lf 13274619 14656905)) (.spT (.lf 12788741 12788741) (.lf 13261630 14650410))) (.lf 19416586 19416586))) (.spC (.spT (.lf 24730086 24730086) (.lf 25713617 28426918)) (.spT (.lf 24715104 24715104) (.lf 25688457 28401758)))) (.spT (.spC (.spT (.lf 13219636 14609055) (.lf 19400006 19400006)) (.spT (.spC (.spT (.lf 12760704 12760704) (.lf 13242276 14615858)) (.spT (.lf 12751411 12751411) (.lf 13229319 14609380))) (.lf 19383548 19383548))) (.spC (.spT (.lf 24700257 24700257) (.lf 25701093 28403486)) (.spT (.lf 24685544 24685544) (.lf 25675969 28378363)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12742144 12742144) (.lf 13222954 14593730)) (.spT (.lf 12732904 12732904) (.lf 13216482 14587257))) (.lf 19367211 19367211)) (.spT (.spC (.spT (.lf 12723690 12723690) (.lf 13216532 14574624)) (.spT (.lf 12714502 12714502) (.lf 13203600 14568158))) (.lf 19350994 19350994))) (.spC (.spT (.lf 24670964 24670964) (.lf 25663603 28355428)) (.spT (.lf 24656516 24656516) (.lf 25663603 28342879)))) (.spT (.spC (.spT (.spC (.spT (.lf 12705339 12705339) (.lf 13197140 14558973)) (.spT (.lf 12696203 12696203) (.lf 13184215 14546048))) (.lf 19334896 19334896)) (.spT (.spC (.spT (.lf 12687092 12687092) (.lf 13177821 14533446)) (.spT (.lf 12678007 12678007) (.lf 13171365 14526989))) (.lf 19318916 19318916))) (.spC (.spT (.lf 24642199 24642199) (.lf 25651109 28332058)) (.spT (.lf 24628012 24628012) (.lf 25638578 28306996))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12668947 12668947) (.lf 13164946 14517696)) (.spT (.lf 12659913 12659913) (.lf 13158496 14504795))) (.lf 19303053 19303053)) (.spT (.spC (.spT (.lf 12650904 12650904) (.lf 13152102 14498656)) (.spT (.lf 12641920 12641920) (.lf 13145658 14485768))) (.lf 19287307 19287307))) (.spC (.spT (.lf 24613954 24613954) (.lf 25626047 28296376)) (.spT (.lf 24600025 24600025) (.lf 25613528 28271338)))) (.spT (.spC (.spT (.spC (.lf 13068620 14421986) (.spT (.lf 12624029 12624029) (.lf 13132431 14473035))) (.lf 19271676 19271676)) (.spT (.spC (.lf 13055870 14401848) (.spT (.lf 12606237 12606237) (.lf 13106869 14440098))) (.lf 19256160 19256160))) (.spC (.spT (.lf 24586223 24586223) (.lf 25613528 28260502)) (.spT (.lf 24572548 24572548) (.lf 25601027 28248001))))))) = true) :=
  ⟨c4_B2b_sub_84, c4_B2b_sub_85⟩

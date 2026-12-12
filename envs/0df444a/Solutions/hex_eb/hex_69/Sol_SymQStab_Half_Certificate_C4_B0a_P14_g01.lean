-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P14_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:11:30.114962+00:00
-- url     : https://prove2.me/submissions/c618510f-21a5-44cb-bb31-ec5d5cee879b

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

private theorem c4_B0a_sub_219_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14731884 14731884) (.lf 16006735 16032185)) (.spT (.lf 14728663 14728663) (.lf 16006735 16024369))) (.lf 21171192 21171192)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14725466 14725466) (.lf 15998919 16024369)) (.spT (.lf 14722293 14722293) (.lf 15998919 16016557))) (.lf 21162002 21162002)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26323929 26323929) (.lf 28872062 28920683)) (.spT (.lf 26312502 26312502) (.lf 28857964 28906586))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14719144 14719144) (.lf 15998919 16016570)) (.spT (.lf 14716019 14716019) (.lf 15991111 16008761))) (.lf 21152950 21152950)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14712918 14712918) (.lf 15991107 16008761)) (.spT (.lf 14709841 14709841) (.lf 15983303 16008761))) (.lf 21144037 21144037)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26301248 26301248) (.lf 28843880 28892488)) (.spT (.lf 26290165 26290165) (.lf 28843880 28878404))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14706789 14706789) (.lf 15983303 16000970)) (.spT (.lf 14703760 14703760) (.lf 15975502 16000970))) (.lf 21135261 21135261)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14700754 14700754) (.lf 15975498 15993169)) (.spT (.lf 14697773 14697773) (.lf 15975498 15993169))) (.lf 21126623 21126623)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26279253 26279253) (.lf 28829796 28878390)) (.spT (.lf 26268513 26268513) (.lf 28815726 28864320))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14694816 14694816) (.lf 15967705 15985381)) (.spT (.lf 14691882 14691882) (.lf 15967705 15985381))) (.lf 21118122 21118122)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14688972 14688972) (.lf 15967702 15985381)) (.spT (.lf 14686086 14686086) (.lf 15959909 15977588))) (.lf 21109757 21109757)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_219_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26257942 26257942) (.lf 28801663 28850250)) (.spT (.lf 26247542 26247542) (.lf 28787599 28836187))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_219 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14731884 14731884) (.lf 16006735 16032185)) (.spT (.lf 14728663 14728663) (.lf 16006735 16024369))) (.lf 21171192 21171192)) (.spT (.spC (.spT (.lf 14725466 14725466) (.lf 15998919 16024369)) (.spT (.lf 14722293 14722293) (.lf 15998919 16016557))) (.lf 21162002 21162002))) (.spC (.spT (.lf 26323929 26323929) (.lf 28872062 28920683)) (.spT (.lf 26312502 26312502) (.lf 28857964 28906586)))) (.spT (.spC (.spT (.spC (.spT (.lf 14719144 14719144) (.lf 15998919 16016570)) (.spT (.lf 14716019 14716019) (.lf 15991111 16008761))) (.lf 21152950 21152950)) (.spT (.spC (.spT (.lf 14712918 14712918) (.lf 15991107 16008761)) (.spT (.lf 14709841 14709841) (.lf 15983303 16008761))) (.lf 21144037 21144037))) (.spC (.spT (.lf 26301248 26301248) (.lf 28843880 28892488)) (.spT (.lf 26290165 26290165) (.lf 28843880 28878404))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14706789 14706789) (.lf 15983303 16000970)) (.spT (.lf 14703760 14703760) (.lf 15975502 16000970))) (.lf 21135261 21135261)) (.spT (.spC (.spT (.lf 14700754 14700754) (.lf 15975498 15993169)) (.spT (.lf 14697773 14697773) (.lf 15975498 15993169))) (.lf 21126623 21126623))) (.spC (.spT (.lf 26279253 26279253) (.lf 28829796 28878390)) (.spT (.lf 26268513 26268513) (.lf 28815726 28864320)))) (.spT (.spC (.spT (.spC (.spT (.lf 14694816 14694816) (.lf 15967705 15985381)) (.spT (.lf 14691882 14691882) (.lf 15967705 15985381))) (.lf 21118122 21118122)) (.spT (.spC (.spT (.lf 14688972 14688972) (.lf 15967702 15985381)) (.spT (.lf 14686086 14686086) (.lf 15959909 15977588))) (.lf 21109757 21109757))) (.spC (.spT (.lf 26257942 26257942) (.lf 28801663 28850250)) (.spT (.lf 26247542 26247542) (.lf 28787599 28836187)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩) (by decide +kernel) c4_B0a_sub_219_p0 c4_B0a_sub_219_p1) c4_B0a_sub_219_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩) (by decide +kernel) c4_B0a_sub_219_p3 c4_B0a_sub_219_p4) c4_B0a_sub_219_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩) (by decide +kernel) c4_B0a_sub_219_p6 c4_B0a_sub_219_p7) c4_B0a_sub_219_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩) (by decide +kernel) c4_B0a_sub_219_p9 c4_B0a_sub_219_p10) c4_B0a_sub_219_p11)))

private theorem c4_B0a_sub_220_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14683223 14683223) (.lf 15953968 15971676)) (.spT (.lf 14680384 14680384) (.lf 15953968 15971676))) (.lf 21101528 21101528)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14677569 14677569) (.lf 15953964 15971676)) (.spT (.lf 14674777 14674777) (.lf 15946178 15963890))) (.lf 21093436 21093436)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26237311 26237311) (.lf 28776883 28825477)) (.spT (.lf 26227248 26227248) (.lf 28776883 28811426))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14672009 14672009) (.lf 15946178 15963903)) (.spT (.lf 14669264 14669264) (.lf 15946178 15963903))) (.lf 21085479 21085479)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14666543 14666543) (.lf 15938395 15954867)) (.spT (.lf 14663846 14663846) (.lf 15938395 15954867))) (.lf 21077657 21077657)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26217355 26217355) (.lf 28762832 28797375)) (.spT (.lf 26207629 26207629) (.lf 28748794 28783337))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14661171 14661171) (.lf 15930609 15953627)) (.spT (.lf 14658521 14658521) (.lf 15930609 15945848))) (.lf 21069970 21069970)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14655893 14655893) (.lf 15930605 15945848)) (.spT (.lf 14653289 14653289) (.lf 15922830 15938073))) (.lf 21062417 21062417)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26198071 26198071) (.lf 28734750 28771798)) (.spT (.lf 26188680 26188680) (.lf 28734750 28771798))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14650708 14650708) (.lf 15922830 15940580)) (.spT (.lf 14648151 14648151) (.lf 15922830 15940580))) (.lf 21054999 21054999)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14645617 14645617) (.lf 15915059 15931558)) (.spT (.lf 14643106 14643106) (.lf 15915059 15931558))) (.lf 21047714 21047714)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_220_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26179456 26179456) (.lf 28720719 28755262)) (.spT (.lf 26170398 26170398) (.lf 28706702 28741245))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_220 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14683223 14683223) (.lf 15953968 15971676)) (.spT (.lf 14680384 14680384) (.lf 15953968 15971676))) (.lf 21101528 21101528)) (.spT (.spC (.spT (.lf 14677569 14677569) (.lf 15953964 15971676)) (.spT (.lf 14674777 14674777) (.lf 15946178 15963890))) (.lf 21093436 21093436))) (.spC (.spT (.lf 26237311 26237311) (.lf 28776883 28825477)) (.spT (.lf 26227248 26227248) (.lf 28776883 28811426)))) (.spT (.spC (.spT (.spC (.spT (.lf 14672009 14672009) (.lf 15946178 15963903)) (.spT (.lf 14669264 14669264) (.lf 15946178 15963903))) (.lf 21085479 21085479)) (.spT (.spC (.spT (.lf 14666543 14666543) (.lf 15938395 15954867)) (.spT (.lf 14663846 14663846) (.lf 15938395 15954867))) (.lf 21077657 21077657))) (.spC (.spT (.lf 26217355 26217355) (.lf 28762832 28797375)) (.spT (.lf 26207629 26207629) (.lf 28748794 28783337))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14661171 14661171) (.lf 15930609 15953627)) (.spT (.lf 14658521 14658521) (.lf 15930609 15945848))) (.lf 21069970 21069970)) (.spT (.spC (.spT (.lf 14655893 14655893) (.lf 15930605 15945848)) (.spT (.lf 14653289 14653289) (.lf 15922830 15938073))) (.lf 21062417 21062417))) (.spC (.spT (.lf 26198071 26198071) (.lf 28734750 28771798)) (.spT (.lf 26188680 26188680) (.lf 28734750 28771798)))) (.spT (.spC (.spT (.spC (.spT (.lf 14650708 14650708) (.lf 15922830 15940580)) (.spT (.lf 14648151 14648151) (.lf 15922830 15940580))) (.lf 21054999 21054999)) (.spT (.spC (.spT (.lf 14645617 14645617) (.lf 15915059 15931558)) (.spT (.lf 14643106 14643106) (.lf 15915059 15931558))) (.lf 21047714 21047714))) (.spC (.spT (.lf 26179456 26179456) (.lf 28720719 28755262)) (.spT (.lf 26170398 26170398) (.lf 28706702 28741245)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩) (by decide +kernel) c4_B0a_sub_220_p0 c4_B0a_sub_220_p1) c4_B0a_sub_220_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩) (by decide +kernel) c4_B0a_sub_220_p3 c4_B0a_sub_220_p4) c4_B0a_sub_220_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩) (by decide +kernel) c4_B0a_sub_220_p6 c4_B0a_sub_220_p7) c4_B0a_sub_220_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩) (by decide +kernel) c4_B0a_sub_220_p9 c4_B0a_sub_220_p10) c4_B0a_sub_220_p11)))

private theorem c4_B0a_sub_221_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14640618 14640618) (.lf 15915082 15930321)) (.spT (.lf 14638153 14638153) (.lf 15907315 15922554))) (.lf 21040563 21040563)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14635712 14635712) (.lf 15907311 15922554)) (.spT (.lf 14633294 14633294) (.lf 15907311 15922554))) (.lf 21033545 21033545)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26161507 26161507) (.lf 28706743 28743760)) (.spT (.lf 26152781 26152781) (.lf 28692733 28729750))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14630898 14630898) (.lf 15899548 15913541)) (.spT (.lf 14628526 14628526) (.lf 15899548 15913541))) (.lf 21026660 21026660)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14626177 14626177) (.lf 15899544 15914791)) (.spT (.lf 14623851 14623851) (.lf 15891784 15907031))) (.lf 21019908 21019908)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26144220 26144220) (.lf 28678723 28715733)) (.spT (.lf 26135824 26135824) (.lf 28678723 28715733))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14621548 14621548) (.lf 15891788 15907038)) (.spT (.lf 14619268 14619268) (.lf 15891788 15907038))) (.lf 21013288 21013288)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14617011 14617011) (.lf 15884032 15898030)) (.spT (.lf 14614777 14614777) (.lf 15884032 15898030))) (.lf 21006799 21006799)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26127593 26127593) (.lf 28664733 28701736)) (.spT (.lf 26119526 26119526) (.lf 28650737 28687740))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14612566 14612566) (.lf 15884032 15899286)) (.spT (.lf 14610377 14610377) (.lf 15876280 15891534))) (.lf 21000443 21000443)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14608212 14608212) (.lf 15876280 15890286)) (.spT (.lf 14606069 14606069) (.lf 15876280 15890286))) (.lf 20994218 20994218)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_221_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26111623 26111623) (.lf 28650737 28687726)) (.spT (.lf 26103883 26103883) (.lf 28636754 28673744))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_221 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14640618 14640618) (.lf 15915082 15930321)) (.spT (.lf 14638153 14638153) (.lf 15907315 15922554))) (.lf 21040563 21040563)) (.spT (.spC (.spT (.lf 14635712 14635712) (.lf 15907311 15922554)) (.spT (.lf 14633294 14633294) (.lf 15907311 15922554))) (.lf 21033545 21033545))) (.spC (.spT (.lf 26161507 26161507) (.lf 28706743 28743760)) (.spT (.lf 26152781 26152781) (.lf 28692733 28729750)))) (.spT (.spC (.spT (.spC (.spT (.lf 14630898 14630898) (.lf 15899548 15913541)) (.spT (.lf 14628526 14628526) (.lf 15899548 15913541))) (.lf 21026660 21026660)) (.spT (.spC (.spT (.lf 14626177 14626177) (.lf 15899544 15914791)) (.spT (.lf 14623851 14623851) (.lf 15891784 15907031))) (.lf 21019908 21019908))) (.spC (.spT (.lf 26144220 26144220) (.lf 28678723 28715733)) (.spT (.lf 26135824 26135824) (.lf 28678723 28715733))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14621548 14621548) (.lf 15891788 15907038)) (.spT (.lf 14619268 14619268) (.lf 15891788 15907038))) (.lf 21013288 21013288)) (.spT (.spC (.spT (.lf 14617011 14617011) (.lf 15884032 15898030)) (.spT (.lf 14614777 14614777) (.lf 15884032 15898030))) (.lf 21006799 21006799))) (.spC (.spT (.lf 26127593 26127593) (.lf 28664733 28701736)) (.spT (.lf 26119526 26119526) (.lf 28650737 28687740)))) (.spT (.spC (.spT (.spC (.spT (.lf 14612566 14612566) (.lf 15884032 15899286)) (.spT (.lf 14610377 14610377) (.lf 15876280 15891534))) (.lf 21000443 21000443)) (.spT (.spC (.spT (.lf 14608212 14608212) (.lf 15876280 15890286)) (.spT (.lf 14606069 14606069) (.lf 15876280 15890286))) (.lf 20994218 20994218))) (.spC (.spT (.lf 26111623 26111623) (.lf 28650737 28687726)) (.spT (.lf 26103883 26103883) (.lf 28636754 28673744)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩) (by decide +kernel) c4_B0a_sub_221_p0 c4_B0a_sub_221_p1) c4_B0a_sub_221_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩) (by decide +kernel) c4_B0a_sub_221_p3 c4_B0a_sub_221_p4) c4_B0a_sub_221_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩) (by decide +kernel) c4_B0a_sub_221_p6 c4_B0a_sub_221_p7) c4_B0a_sub_221_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩) (by decide +kernel) c4_B0a_sub_221_p9 c4_B0a_sub_221_p10) c4_B0a_sub_221_p11)))

private theorem c4_B0a_sub_222_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14603949 14603949) (.lf 15876280 15890291)) (.spT (.lf 14601852 14601852) (.lf 15868532 15882542))) (.lf 20988125 20988125)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14599778 14599778) (.lf 15868532 15882542)) (.spT (.lf 14597726 14597726) (.lf 15868532 15882542))) (.lf 20982162 20982162)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26096306 26096306) (.lf 28636754 28659761)) (.spT (.lf 26088892 26088892) (.lf 28622778 28659761))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14595698 14595698) (.lf 15860783 15874798)) (.spT (.lf 14593691 14593691) (.lf 15860783 15874798))) (.lf 20976330 20976330)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14591708 14591708) (.lf 15860783 15874798)) (.spT (.lf 14589747 14589747) (.lf 15860783 15874798))) (.lf 20970629 20970629)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26081641 26081641) (.lf 28622771 28645778)) (.spT (.lf 26074552 26074552) (.lf 28608802 28631809))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14587809 14587809) (.lf 15853035 15867054)) (.spT (.lf 14585893 14585893) (.lf 15853035 15867054))) (.lf 20965057 20965057)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14584000 14584000) (.lf 15853035 15867054)) (.spT (.lf 14582130 14582130) (.lf 15853035 15867054))) (.lf 20959616 20959616)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26067625 26067625) (.lf 28608789 28631795)) (.spT (.lf 26060859 26060859) (.lf 28594826 28617833))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14580282 14580282) (.lf 15845298 15859322)) (.spT (.lf 14578457 14578457) (.lf 15845298 15859322))) (.lf 20954304 20954304)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14576654 14576654) (.lf 15845294 15859318)) (.spT (.lf 14574874 14574874) (.lf 15845294 15859318))) (.lf 20949122 20949122)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_222_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26054254 26054254) (.lf 28594826 28617833)) (.spT (.lf 26047811 26047811) (.lf 28580871 28603877))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_222 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14603949 14603949) (.lf 15876280 15890291)) (.spT (.lf 14601852 14601852) (.lf 15868532 15882542))) (.lf 20988125 20988125)) (.spT (.spC (.spT (.lf 14599778 14599778) (.lf 15868532 15882542)) (.spT (.lf 14597726 14597726) (.lf 15868532 15882542))) (.lf 20982162 20982162))) (.spC (.spT (.lf 26096306 26096306) (.lf 28636754 28659761)) (.spT (.lf 26088892 26088892) (.lf 28622778 28659761)))) (.spT (.spC (.spT (.spC (.spT (.lf 14595698 14595698) (.lf 15860783 15874798)) (.spT (.lf 14593691 14593691) (.lf 15860783 15874798))) (.lf 20976330 20976330)) (.spT (.spC (.spT (.lf 14591708 14591708) (.lf 15860783 15874798)) (.spT (.lf 14589747 14589747) (.lf 15860783 15874798))) (.lf 20970629 20970629))) (.spC (.spT (.lf 26081641 26081641) (.lf 28622771 28645778)) (.spT (.lf 26074552 26074552) (.lf 28608802 28631809))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14587809 14587809) (.lf 15853035 15867054)) (.spT (.lf 14585893 14585893) (.lf 15853035 15867054))) (.lf 20965057 20965057)) (.spT (.spC (.spT (.lf 14584000 14584000) (.lf 15853035 15867054)) (.spT (.lf 14582130 14582130) (.lf 15853035 15867054))) (.lf 20959616 20959616))) (.spC (.spT (.lf 26067625 26067625) (.lf 28608789 28631795)) (.spT (.lf 26060859 26060859) (.lf 28594826 28617833)))) (.spT (.spC (.spT (.spC (.spT (.lf 14580282 14580282) (.lf 15845298 15859322)) (.spT (.lf 14578457 14578457) (.lf 15845298 15859322))) (.lf 20954304 20954304)) (.spT (.spC (.spT (.lf 14576654 14576654) (.lf 15845294 15859318)) (.spT (.lf 14574874 14574874) (.lf 15845294 15859318))) (.lf 20949122 20949122))) (.spC (.spT (.lf 26054254 26054254) (.lf 28594826 28617833)) (.spT (.lf 26047811 26047811) (.lf 28580871 28603877)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩) (by decide +kernel) c4_B0a_sub_222_p0 c4_B0a_sub_222_p1) c4_B0a_sub_222_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩) (by decide +kernel) c4_B0a_sub_222_p3 c4_B0a_sub_222_p4) c4_B0a_sub_222_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩) (by decide +kernel) c4_B0a_sub_222_p6 c4_B0a_sub_222_p7) c4_B0a_sub_222_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩) (by decide +kernel) c4_B0a_sub_222_p9 c4_B0a_sub_222_p10) c4_B0a_sub_222_p11)))

private theorem c4_B0a_sub_223_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14573116 14573116) (.lf 15837569 15851591)) (.spT (.lf 14571381 14571381) (.lf 15837569 15851591))) (.lf 20944069 20944069)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14569668 14569668) (.lf 15837569 15851591)) (.spT (.lf 14567977 14567977) (.lf 15837569 15843858))) (.lf 20939146 20939146)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26041528 26041528) (.lf 28580878 28603878)) (.spT (.lf 26035406 26035406) (.lf 28566929 28589930))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14566309 14566309) (.lf 15829835 15843862)) (.spT (.lf 14564663 14564663) (.lf 15829835 15843862))) (.lf 20934351 20934351)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14563040 14563040) (.lf 15829835 15843862)) (.spT (.lf 14561439 14561439) (.lf 15829835 15836133))) (.lf 20929684 20929684)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26029444 26029444) (.lf 28566922 28589923)) (.spT (.lf 26023642 26023642) (.lf 28552980 28575981))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14559860 14559860) (.lf 15829835 15836130)) (.spT (.lf 14558304 14558304) (.lf 15822110 15836130))) (.lf 20925146 20925146)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14556770 14556770) (.lf 15822110 15836130)) (.spT (.lf 14555258 14555258) (.lf 15822110 15836130))) (.lf 20920737 20920737)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26018000 26018000) (.lf 28552980 28575970)) (.spT (.lf 26012517 26012517) (.lf 28539045 28562035))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14553769 14553769) (.lf 15822106 15833643)) (.spT (.lf 14552302 14552302) (.lf 15822106 15833643))) (.lf 20916455 20916455)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14550857 14550857) (.lf 15814384 15825922)) (.spT (.lf 14549434 14549434) (.lf 15814384 15825922))) (.lf 20912302 20912302)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_223_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26007193 26007193) (.lf 28539045 28564518)) (.spT (.lf 26002029 26002029) (.lf 28539045 28550583))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_223 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14573116 14573116) (.lf 15837569 15851591)) (.spT (.lf 14571381 14571381) (.lf 15837569 15851591))) (.lf 20944069 20944069)) (.spT (.spC (.spT (.lf 14569668 14569668) (.lf 15837569 15851591)) (.spT (.lf 14567977 14567977) (.lf 15837569 15843858))) (.lf 20939146 20939146))) (.spC (.spT (.lf 26041528 26041528) (.lf 28580878 28603878)) (.spT (.lf 26035406 26035406) (.lf 28566929 28589930)))) (.spT (.spC (.spT (.spC (.spT (.lf 14566309 14566309) (.lf 15829835 15843862)) (.spT (.lf 14564663 14564663) (.lf 15829835 15843862))) (.lf 20934351 20934351)) (.spT (.spC (.spT (.lf 14563040 14563040) (.lf 15829835 15843862)) (.spT (.lf 14561439 14561439) (.lf 15829835 15836133))) (.lf 20929684 20929684))) (.spC (.spT (.lf 26029444 26029444) (.lf 28566922 28589923)) (.spT (.lf 26023642 26023642) (.lf 28552980 28575981))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14559860 14559860) (.lf 15829835 15836130)) (.spT (.lf 14558304 14558304) (.lf 15822110 15836130))) (.lf 20925146 20925146)) (.spT (.spC (.spT (.lf 14556770 14556770) (.lf 15822110 15836130)) (.spT (.lf 14555258 14555258) (.lf 15822110 15836130))) (.lf 20920737 20920737))) (.spC (.spT (.lf 26018000 26018000) (.lf 28552980 28575970)) (.spT (.lf 26012517 26012517) (.lf 28539045 28562035)))) (.spT (.spC (.spT (.spC (.spT (.lf 14553769 14553769) (.lf 15822106 15833643)) (.spT (.lf 14552302 14552302) (.lf 15822106 15833643))) (.lf 20916455 20916455)) (.spT (.spC (.spT (.lf 14550857 14550857) (.lf 15814384 15825922)) (.spT (.lf 14549434 14549434) (.lf 15814384 15825922))) (.lf 20912302 20912302))) (.spC (.spT (.lf 26007193 26007193) (.lf 28539045 28564518)) (.spT (.lf 26002029 26002029) (.lf 28539045 28550583)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩) (by decide +kernel) c4_B0a_sub_223_p0 c4_B0a_sub_223_p1) c4_B0a_sub_223_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩) (by decide +kernel) c4_B0a_sub_223_p3 c4_B0a_sub_223_p4) c4_B0a_sub_223_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩) (by decide +kernel) c4_B0a_sub_223_p6 c4_B0a_sub_223_p7) c4_B0a_sub_223_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩) (by decide +kernel) c4_B0a_sub_223_p9 c4_B0a_sub_223_p10) c4_B0a_sub_223_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14731884 14731884) (.lf 16006735 16032185)) (.spT (.lf 14728663 14728663) (.lf 16006735 16024369))) (.lf 21171192 21171192)) (.spT (.spC (.spT (.lf 14725466 14725466) (.lf 15998919 16024369)) (.spT (.lf 14722293 14722293) (.lf 15998919 16016557))) (.lf 21162002 21162002))) (.spC (.spT (.lf 26323929 26323929) (.lf 28872062 28920683)) (.spT (.lf 26312502 26312502) (.lf 28857964 28906586)))) (.spT (.spC (.spT (.spC (.spT (.lf 14719144 14719144) (.lf 15998919 16016570)) (.spT (.lf 14716019 14716019) (.lf 15991111 16008761))) (.lf 21152950 21152950)) (.spT (.spC (.spT (.lf 14712918 14712918) (.lf 15991107 16008761)) (.spT (.lf 14709841 14709841) (.lf 15983303 16008761))) (.lf 21144037 21144037))) (.spC (.spT (.lf 26301248 26301248) (.lf 28843880 28892488)) (.spT (.lf 26290165 26290165) (.lf 28843880 28878404))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14706789 14706789) (.lf 15983303 16000970)) (.spT (.lf 14703760 14703760) (.lf 15975502 16000970))) (.lf 21135261 21135261)) (.spT (.spC (.spT (.lf 14700754 14700754) (.lf 15975498 15993169)) (.spT (.lf 14697773 14697773) (.lf 15975498 15993169))) (.lf 21126623 21126623))) (.spC (.spT (.lf 26279253 26279253) (.lf 28829796 28878390)) (.spT (.lf 26268513 26268513) (.lf 28815726 28864320)))) (.spT (.spC (.spT (.spC (.spT (.lf 14694816 14694816) (.lf 15967705 15985381)) (.spT (.lf 14691882 14691882) (.lf 15967705 15985381))) (.lf 21118122 21118122)) (.spT (.spC (.spT (.lf 14688972 14688972) (.lf 15967702 15985381)) (.spT (.lf 14686086 14686086) (.lf 15959909 15977588))) (.lf 21109757 21109757))) (.spC (.spT (.lf 26257942 26257942) (.lf 28801663 28850250)) (.spT (.lf 26247542 26247542) (.lf 28787599 28836187)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14683223 14683223) (.lf 15953968 15971676)) (.spT (.lf 14680384 14680384) (.lf 15953968 15971676))) (.lf 21101528 21101528)) (.spT (.spC (.spT (.lf 14677569 14677569) (.lf 15953964 15971676)) (.spT (.lf 14674777 14674777) (.lf 15946178 15963890))) (.lf 21093436 21093436))) (.spC (.spT (.lf 26237311 26237311) (.lf 28776883 28825477)) (.spT (.lf 26227248 26227248) (.lf 28776883 28811426)))) (.spT (.spC (.spT (.spC (.spT (.lf 14672009 14672009) (.lf 15946178 15963903)) (.spT (.lf 14669264 14669264) (.lf 15946178 15963903))) (.lf 21085479 21085479)) (.spT (.spC (.spT (.lf 14666543 14666543) (.lf 15938395 15954867)) (.spT (.lf 14663846 14663846) (.lf 15938395 15954867))) (.lf 21077657 21077657))) (.spC (.spT (.lf 26217355 26217355) (.lf 28762832 28797375)) (.spT (.lf 26207629 26207629) (.lf 28748794 28783337))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14661171 14661171) (.lf 15930609 15953627)) (.spT (.lf 14658521 14658521) (.lf 15930609 15945848))) (.lf 21069970 21069970)) (.spT (.spC (.spT (.lf 14655893 14655893) (.lf 15930605 15945848)) (.spT (.lf 14653289 14653289) (.lf 15922830 15938073))) (.lf 21062417 21062417))) (.spC (.spT (.lf 26198071 26198071) (.lf 28734750 28771798)) (.spT (.lf 26188680 26188680) (.lf 28734750 28771798)))) (.spT (.spC (.spT (.spC (.spT (.lf 14650708 14650708) (.lf 15922830 15940580)) (.spT (.lf 14648151 14648151) (.lf 15922830 15940580))) (.lf 21054999 21054999)) (.spT (.spC (.spT (.lf 14645617 14645617) (.lf 15915059 15931558)) (.spT (.lf 14643106 14643106) (.lf 15915059 15931558))) (.lf 21047714 21047714))) (.spC (.spT (.lf 26179456 26179456) (.lf 28720719 28755262)) (.spT (.lf 26170398 26170398) (.lf 28706702 28741245)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14640618 14640618) (.lf 15915082 15930321)) (.spT (.lf 14638153 14638153) (.lf 15907315 15922554))) (.lf 21040563 21040563)) (.spT (.spC (.spT (.lf 14635712 14635712) (.lf 15907311 15922554)) (.spT (.lf 14633294 14633294) (.lf 15907311 15922554))) (.lf 21033545 21033545))) (.spC (.spT (.lf 26161507 26161507) (.lf 28706743 28743760)) (.spT (.lf 26152781 26152781) (.lf 28692733 28729750)))) (.spT (.spC (.spT (.spC (.spT (.lf 14630898 14630898) (.lf 15899548 15913541)) (.spT (.lf 14628526 14628526) (.lf 15899548 15913541))) (.lf 21026660 21026660)) (.spT (.spC (.spT (.lf 14626177 14626177) (.lf 15899544 15914791)) (.spT (.lf 14623851 14623851) (.lf 15891784 15907031))) (.lf 21019908 21019908))) (.spC (.spT (.lf 26144220 26144220) (.lf 28678723 28715733)) (.spT (.lf 26135824 26135824) (.lf 28678723 28715733))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14621548 14621548) (.lf 15891788 15907038)) (.spT (.lf 14619268 14619268) (.lf 15891788 15907038))) (.lf 21013288 21013288)) (.spT (.spC (.spT (.lf 14617011 14617011) (.lf 15884032 15898030)) (.spT (.lf 14614777 14614777) (.lf 15884032 15898030))) (.lf 21006799 21006799))) (.spC (.spT (.lf 26127593 26127593) (.lf 28664733 28701736)) (.spT (.lf 26119526 26119526) (.lf 28650737 28687740)))) (.spT (.spC (.spT (.spC (.spT (.lf 14612566 14612566) (.lf 15884032 15899286)) (.spT (.lf 14610377 14610377) (.lf 15876280 15891534))) (.lf 21000443 21000443)) (.spT (.spC (.spT (.lf 14608212 14608212) (.lf 15876280 15890286)) (.spT (.lf 14606069 14606069) (.lf 15876280 15890286))) (.lf 20994218 20994218))) (.spC (.spT (.lf 26111623 26111623) (.lf 28650737 28687726)) (.spT (.lf 26103883 26103883) (.lf 28636754 28673744)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14603949 14603949) (.lf 15876280 15890291)) (.spT (.lf 14601852 14601852) (.lf 15868532 15882542))) (.lf 20988125 20988125)) (.spT (.spC (.spT (.lf 14599778 14599778) (.lf 15868532 15882542)) (.spT (.lf 14597726 14597726) (.lf 15868532 15882542))) (.lf 20982162 20982162))) (.spC (.spT (.lf 26096306 26096306) (.lf 28636754 28659761)) (.spT (.lf 26088892 26088892) (.lf 28622778 28659761)))) (.spT (.spC (.spT (.spC (.spT (.lf 14595698 14595698) (.lf 15860783 15874798)) (.spT (.lf 14593691 14593691) (.lf 15860783 15874798))) (.lf 20976330 20976330)) (.spT (.spC (.spT (.lf 14591708 14591708) (.lf 15860783 15874798)) (.spT (.lf 14589747 14589747) (.lf 15860783 15874798))) (.lf 20970629 20970629))) (.spC (.spT (.lf 26081641 26081641) (.lf 28622771 28645778)) (.spT (.lf 26074552 26074552) (.lf 28608802 28631809))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14587809 14587809) (.lf 15853035 15867054)) (.spT (.lf 14585893 14585893) (.lf 15853035 15867054))) (.lf 20965057 20965057)) (.spT (.spC (.spT (.lf 14584000 14584000) (.lf 15853035 15867054)) (.spT (.lf 14582130 14582130) (.lf 15853035 15867054))) (.lf 20959616 20959616))) (.spC (.spT (.lf 26067625 26067625) (.lf 28608789 28631795)) (.spT (.lf 26060859 26060859) (.lf 28594826 28617833)))) (.spT (.spC (.spT (.spC (.spT (.lf 14580282 14580282) (.lf 15845298 15859322)) (.spT (.lf 14578457 14578457) (.lf 15845298 15859322))) (.lf 20954304 20954304)) (.spT (.spC (.spT (.lf 14576654 14576654) (.lf 15845294 15859318)) (.spT (.lf 14574874 14574874) (.lf 15845294 15859318))) (.lf 20949122 20949122))) (.spC (.spT (.lf 26054254 26054254) (.lf 28594826 28617833)) (.spT (.lf 26047811 26047811) (.lf 28580871 28603877)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14573116 14573116) (.lf 15837569 15851591)) (.spT (.lf 14571381 14571381) (.lf 15837569 15851591))) (.lf 20944069 20944069)) (.spT (.spC (.spT (.lf 14569668 14569668) (.lf 15837569 15851591)) (.spT (.lf 14567977 14567977) (.lf 15837569 15843858))) (.lf 20939146 20939146))) (.spC (.spT (.lf 26041528 26041528) (.lf 28580878 28603878)) (.spT (.lf 26035406 26035406) (.lf 28566929 28589930)))) (.spT (.spC (.spT (.spC (.spT (.lf 14566309 14566309) (.lf 15829835 15843862)) (.spT (.lf 14564663 14564663) (.lf 15829835 15843862))) (.lf 20934351 20934351)) (.spT (.spC (.spT (.lf 14563040 14563040) (.lf 15829835 15843862)) (.spT (.lf 14561439 14561439) (.lf 15829835 15836133))) (.lf 20929684 20929684))) (.spC (.spT (.lf 26029444 26029444) (.lf 28566922 28589923)) (.spT (.lf 26023642 26023642) (.lf 28552980 28575981))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14559860 14559860) (.lf 15829835 15836130)) (.spT (.lf 14558304 14558304) (.lf 15822110 15836130))) (.lf 20925146 20925146)) (.spT (.spC (.spT (.lf 14556770 14556770) (.lf 15822110 15836130)) (.spT (.lf 14555258 14555258) (.lf 15822110 15836130))) (.lf 20920737 20920737))) (.spC (.spT (.lf 26018000 26018000) (.lf 28552980 28575970)) (.spT (.lf 26012517 26012517) (.lf 28539045 28562035)))) (.spT (.spC (.spT (.spC (.spT (.lf 14553769 14553769) (.lf 15822106 15833643)) (.spT (.lf 14552302 14552302) (.lf 15822106 15833643))) (.lf 20916455 20916455)) (.spT (.spC (.spT (.lf 14550857 14550857) (.lf 15814384 15825922)) (.spT (.lf 14549434 14549434) (.lf 15814384 15825922))) (.lf 20912302 20912302))) (.spC (.spT (.lf 26007193 26007193) (.lf 28539045 28564518)) (.spT (.lf 26002029 26002029) (.lf 28539045 28550583)))))) = true) :=
  ⟨c4_B0a_sub_219, c4_B0a_sub_220, c4_B0a_sub_221, c4_B0a_sub_222, c4_B0a_sub_223⟩

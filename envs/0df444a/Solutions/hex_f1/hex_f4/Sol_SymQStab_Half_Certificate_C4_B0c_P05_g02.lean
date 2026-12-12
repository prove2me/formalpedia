-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P05_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:43:52.594912+00:00
-- url     : https://prove2.me/submissions/383c469e-9ac8-4d3a-8953-c9ce39d972ed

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

private theorem c4_B0c_sub_88_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13614924 13614924) (.lf 14745362 15149725)) (.spT (.lf 13583004 13583004) (.lf 14709468 15106652))) (.lf 20252844 20252844)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13551285 13551285) (.lf 14673405 15070882)) (.spT (.lf 13519766 13519766) (.lf 14644802 15042279))) (.lf 20179755 20179755)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25575968 25575968) (.lf 27842250 28622820)) (.spT (.lf 25495159 25495159) (.lf 27747364 28527934))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13488445 13488445) (.lf 14607793 15006574)) (.spT (.lf 13457319 13457319) (.lf 14586416 14985196))) (.lf 20107637 20107637)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13426388 13426388) (.lf 14550787 14949858)) (.spT (.lf 13395649 13395649) (.lf 14522395 14921466))) (.lf 20036471 20036471)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25415460 25415460) (.lf 27669495 28449006)) (.spT (.lf 25336852 25336852) (.lf 27588590 28368101))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13365100 13365100) (.lf 14480273 14872879)) (.spT (.lf 13334739 13334739) (.lf 14452046 14844652))) (.lf 19966239 19966239)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13304566 13304566) (.lf 14423875 14816795)) (.spT (.lf 13274577 13274577) (.lf 14395758 14788679))) (.lf 19896924 19896924)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25259313 25259313) (.lf 27511080 28292044)) (.spT (.lf 25182825 25182825) (.lf 27430599 28211563))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13244773 13244773) (.lf 14360605 14753541)) (.spT (.lf 13215150 13215150) (.lf 14332612 14725547))) (.lf 19828510 19828510)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13185707 13185707) (.lf 14304564 14699081)) (.spT (.lf 13156442 13156442) (.lf 14276679 14671197))) (.lf 19760979 19760979)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_88_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25107367 25107367) (.lf 27350288 28130236)) (.spT (.lf 25032921 25032921) (.lf 27270316 28050265))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_88 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13614924 13614924) (.lf 14745362 15149725)) (.spT (.lf 13583004 13583004) (.lf 14709468 15106652))) (.lf 20252844 20252844)) (.spT (.spC (.spT (.lf 13551285 13551285) (.lf 14673405 15070882)) (.spT (.lf 13519766 13519766) (.lf 14644802 15042279))) (.lf 20179755 20179755))) (.spC (.spT (.lf 25575968 25575968) (.lf 27842250 28622820)) (.spT (.lf 25495159 25495159) (.lf 27747364 28527934)))) (.spT (.spC (.spT (.spC (.spT (.lf 13488445 13488445) (.lf 14607793 15006574)) (.spT (.lf 13457319 13457319) (.lf 14586416 14985196))) (.lf 20107637 20107637)) (.spT (.spC (.spT (.lf 13426388 13426388) (.lf 14550787 14949858)) (.spT (.lf 13395649 13395649) (.lf 14522395 14921466))) (.lf 20036471 20036471))) (.spC (.spT (.lf 25415460 25415460) (.lf 27669495 28449006)) (.spT (.lf 25336852 25336852) (.lf 27588590 28368101))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13365100 13365100) (.lf 14480273 14872879)) (.spT (.lf 13334739 13334739) (.lf 14452046 14844652))) (.lf 19966239 19966239)) (.spT (.spC (.spT (.lf 13304566 13304566) (.lf 14423875 14816795)) (.spT (.lf 13274577 13274577) (.lf 14395758 14788679))) (.lf 19896924 19896924))) (.spC (.spT (.lf 25259313 25259313) (.lf 27511080 28292044)) (.spT (.lf 25182825 25182825) (.lf 27430599 28211563)))) (.spT (.spC (.spT (.spC (.spT (.lf 13244773 13244773) (.lf 14360605 14753541)) (.spT (.lf 13215150 13215150) (.lf 14332612 14725547))) (.lf 19828510 19828510)) (.spT (.spC (.spT (.lf 13185707 13185707) (.lf 14304564 14699081)) (.spT (.lf 13156442 13156442) (.lf 14276679 14671197))) (.lf 19760979 19760979))) (.spC (.spT (.lf 25107367 25107367) (.lf 27350288 28130236)) (.spT (.lf 25032921 25032921) (.lf 27270316 28050265)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩) (by decide +kernel) c4_B0c_sub_88_p0 c4_B0c_sub_88_p1) c4_B0c_sub_88_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩) (by decide +kernel) c4_B0c_sub_88_p3 c4_B0c_sub_88_p4) c4_B0c_sub_88_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩) (by decide +kernel) c4_B0c_sub_88_p6 c4_B0c_sub_88_p7) c4_B0c_sub_88_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩) (by decide +kernel) c4_B0c_sub_88_p9 c4_B0c_sub_88_p10) c4_B0c_sub_88_p11)))

private theorem c4_B0c_sub_89_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13127355 13127355) (.lf 14239514 14633072)) (.spT (.lf 13098443 13098443) (.lf 14218676 14612234))) (.lf 19694316 19694316)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13069704 13069704) (.lf 14184000 14577841)) (.spT (.lf 13041138 13041138) (.lf 14156324 14550164))) (.lf 19628505 19628505)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24959468 24959468) (.lf 27202276 27982337)) (.spT (.lf 24886990 24886990) (.lf 27122776 27902836))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13012742 13012742) (.lf 14121821 14509958)) (.spT (.lf 12984515 12984515) (.lf 14094293 14482430))) (.lf 19563531 19563531)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12956456 12956456) (.lf 14066872 14455317)) (.spT (.lf 12928563 12928563) (.lf 14039451 14427896))) (.lf 19499380 19499380)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24815471 24815471) (.lf 27046505 27825541)) (.spT (.lf 24744892 24744892) (.lf 26980570 27759607))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12900835 12900835) (.lf 14012089 14401777)) (.spT (.lf 12873270 12873270) (.lf 13984761 14374450))) (.lf 19436035 19436035)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12845866 12845866) (.lf 13957514 14347508)) (.spT (.lf 12818623 12818623) (.lf 13930293 14320287))) (.lf 19373484 19373484)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24675237 24675237) (.lf 26904904 27682925)) (.spT (.lf 24606491 24606491) (.lf 26826158 27604179))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12791539 12791539) (.lf 13903092 14292970)) (.spT (.lf 12764613 12764613) (.lf 13869165 14259044))) (.lf 19311712 19311712)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12737842 12737842) (.lf 13848889 14239044)) (.spT (.lf 12711227 12711227) (.lf 13821853 14212009))) (.lf 19250706 19250706)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_89_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24538636 24538636) (.lf 26760767 27537873)) (.spT (.lf 24471658 24471658) (.lf 26695528 27472634))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_89 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13127355 13127355) (.lf 14239514 14633072)) (.spT (.lf 13098443 13098443) (.lf 14218676 14612234))) (.lf 19694316 19694316)) (.spT (.spC (.spT (.lf 13069704 13069704) (.lf 14184000 14577841)) (.spT (.lf 13041138 13041138) (.lf 14156324 14550164))) (.lf 19628505 19628505))) (.spC (.spT (.lf 24959468 24959468) (.lf 27202276 27982337)) (.spT (.lf 24886990 24886990) (.lf 27122776 27902836)))) (.spT (.spC (.spT (.spC (.spT (.lf 13012742 13012742) (.lf 14121821 14509958)) (.spT (.lf 12984515 12984515) (.lf 14094293 14482430))) (.lf 19563531 19563531)) (.spT (.spC (.spT (.lf 12956456 12956456) (.lf 14066872 14455317)) (.spT (.lf 12928563 12928563) (.lf 14039451 14427896))) (.lf 19499380 19499380))) (.spC (.spT (.lf 24815471 24815471) (.lf 27046505 27825541)) (.spT (.lf 24744892 24744892) (.lf 26980570 27759607))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12900835 12900835) (.lf 14012089 14401777)) (.spT (.lf 12873270 12873270) (.lf 13984761 14374450))) (.lf 19436035 19436035)) (.spT (.spC (.spT (.lf 12845866 12845866) (.lf 13957514 14347508)) (.spT (.lf 12818623 12818623) (.lf 13930293 14320287))) (.lf 19373484 19373484))) (.spC (.spT (.lf 24675237 24675237) (.lf 26904904 27682925)) (.spT (.lf 24606491 24606491) (.lf 26826158 27604179)))) (.spT (.spC (.spT (.spC (.spT (.lf 12791539 12791539) (.lf 13903092 14292970)) (.spT (.lf 12764613 12764613) (.lf 13869165 14259044))) (.lf 19311712 19311712)) (.spT (.spC (.spT (.lf 12737842 12737842) (.lf 13848889 14239044)) (.spT (.lf 12711227 12711227) (.lf 13821853 14212009))) (.lf 19250706 19250706))) (.spC (.spT (.lf 24538636 24538636) (.lf 26760767 27537873)) (.spT (.lf 24471658 24471658) (.lf 26695528 27472634)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩) (by decide +kernel) c4_B0c_sub_89_p0 c4_B0c_sub_89_p1) c4_B0c_sub_89_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩) (by decide +kernel) c4_B0c_sub_89_p3 c4_B0c_sub_89_p4) c4_B0c_sub_89_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩) (by decide +kernel) c4_B0c_sub_89_p6 c4_B0c_sub_89_p7) c4_B0c_sub_89_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩) (by decide +kernel) c4_B0c_sub_89_p9 c4_B0c_sub_89_p10) c4_B0c_sub_89_p11)))

private theorem c4_B0c_sub_90_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12684765 12684765) (.lf 13794911 14183753)) (.spT (.lf 12658455 12658455) (.lf 13761248 14150090))) (.lf 18894911 19418154)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12632296 12632296) (.lf 13741070 14130119)) (.spT (.lf 12606287 12606287) (.lf 13707506 14089843))) (.lf 18839555 19362611)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24405541 24405541) (.lf 26617371 27396032)) (.spT (.lf 24340271 24340271) (.lf 26552514 27331175))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12580426 12580426) (.lf 13680864 14064387)) (.spT (.lf 12554712 12554712) (.lf 13654118 14037640))) (.spC (.lf 18829577 19353271) (.lf 18829577 19353271))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12529144 12529144) (.lf 13627394 14011179)) (.spT (.lf 12503721 12503721) (.lf 13607403 13991188))) (.spC (.lf 18765155 19288632) (.lf 18765155 19288632))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24275833 24275833) (.lf 26490687 27268370)) (.spT (.lf 24212213 24212213) (.lf 26426107 27203790))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12478441 12478441) (.lf 13582557 13967477)) (.spT (.lf 12453303 12453303) (.lf 13556106 13941026))) (.spC (.lf 18708072 19232198) (.lf 18708072 19232198))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12428306 12428306) (.lf 13529616 13914759)) (.spT (.lf 12403449 12403449) (.lf 13503243 13888386))) (.spC (.lf 18653317 19177258) (.lf 18653317 19177258))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24149397 24149397) (.lf 26351671 27128380)) (.spT (.lf 24087371 24087371) (.lf 26287368 27064077))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12378730 12378730) (.lf 13481667 13861312)) (.spT (.lf 12354149 12354149) (.lf 13455400 13835044))) (.spC (.lf 18578155 19102606) (.lf 18578155 19102606))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12329705 12329705) (.lf 13422604 13801233)) (.spT (.lf 12305395 12305395) (.lf 13402961 13781590))) (.spC (.lf 18523833 19040297) (.lf 18523833 19040297))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_90_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24026123 24026123) (.lf 26223339 26999161)) (.spT (.lf 23965639 23965639) (.lf 29142576 29142576))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_90 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12684765 12684765) (.lf 13794911 14183753)) (.spT (.lf 12658455 12658455) (.lf 13761248 14150090))) (.lf 18894911 19418154)) (.spT (.spC (.spT (.lf 12632296 12632296) (.lf 13741070 14130119)) (.spT (.lf 12606287 12606287) (.lf 13707506 14089843))) (.lf 18839555 19362611))) (.spC (.spT (.lf 24405541 24405541) (.lf 26617371 27396032)) (.spT (.lf 24340271 24340271) (.lf 26552514 27331175)))) (.spT (.spC (.spT (.spC (.spT (.lf 12580426 12580426) (.lf 13680864 14064387)) (.spT (.lf 12554712 12554712) (.lf 13654118 14037640))) (.spC (.lf 18829577 19353271) (.lf 18829577 19353271))) (.spT (.spC (.spT (.lf 12529144 12529144) (.lf 13627394 14011179)) (.spT (.lf 12503721 12503721) (.lf 13607403 13991188))) (.spC (.lf 18765155 19288632) (.lf 18765155 19288632)))) (.spC (.spT (.lf 24275833 24275833) (.lf 26490687 27268370)) (.spT (.lf 24212213 24212213) (.lf 26426107 27203790))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12478441 12478441) (.lf 13582557 13967477)) (.spT (.lf 12453303 12453303) (.lf 13556106 13941026))) (.spC (.lf 18708072 19232198) (.lf 18708072 19232198))) (.spT (.spC (.spT (.lf 12428306 12428306) (.lf 13529616 13914759)) (.spT (.lf 12403449 12403449) (.lf 13503243 13888386))) (.spC (.lf 18653317 19177258) (.lf 18653317 19177258)))) (.spC (.spT (.lf 24149397 24149397) (.lf 26351671 27128380)) (.spT (.lf 24087371 24087371) (.lf 26287368 27064077)))) (.spT (.spC (.spT (.spC (.spT (.lf 12378730 12378730) (.lf 13481667 13861312)) (.spT (.lf 12354149 12354149) (.lf 13455400 13835044))) (.spC (.lf 18578155 19102606) (.lf 18578155 19102606))) (.spT (.spC (.spT (.lf 12329705 12329705) (.lf 13422604 13801233)) (.spT (.lf 12305395 12305395) (.lf 13402961 13781590))) (.spC (.lf 18523833 19040297) (.lf 18523833 19040297)))) (.spC (.spT (.lf 24026123 24026123) (.lf 26223339 26999161)) (.spT (.lf 23965639 23965639) (.lf 29142576 29142576)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩) (by decide +kernel) c4_B0c_sub_90_p0 c4_B0c_sub_90_p1) c4_B0c_sub_90_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩) (by decide +kernel) c4_B0c_sub_90_p3 c4_B0c_sub_90_p4) c4_B0c_sub_90_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩) (by decide +kernel) c4_B0c_sub_90_p6 c4_B0c_sub_90_p7) c4_B0c_sub_90_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩) (by decide +kernel) c4_B0c_sub_90_p9 c4_B0c_sub_90_p10) c4_B0c_sub_90_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13614924 13614924) (.lf 14745362 15149725)) (.spT (.lf 13583004 13583004) (.lf 14709468 15106652))) (.lf 20252844 20252844)) (.spT (.spC (.spT (.lf 13551285 13551285) (.lf 14673405 15070882)) (.spT (.lf 13519766 13519766) (.lf 14644802 15042279))) (.lf 20179755 20179755))) (.spC (.spT (.lf 25575968 25575968) (.lf 27842250 28622820)) (.spT (.lf 25495159 25495159) (.lf 27747364 28527934)))) (.spT (.spC (.spT (.spC (.spT (.lf 13488445 13488445) (.lf 14607793 15006574)) (.spT (.lf 13457319 13457319) (.lf 14586416 14985196))) (.lf 20107637 20107637)) (.spT (.spC (.spT (.lf 13426388 13426388) (.lf 14550787 14949858)) (.spT (.lf 13395649 13395649) (.lf 14522395 14921466))) (.lf 20036471 20036471))) (.spC (.spT (.lf 25415460 25415460) (.lf 27669495 28449006)) (.spT (.lf 25336852 25336852) (.lf 27588590 28368101))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13365100 13365100) (.lf 14480273 14872879)) (.spT (.lf 13334739 13334739) (.lf 14452046 14844652))) (.lf 19966239 19966239)) (.spT (.spC (.spT (.lf 13304566 13304566) (.lf 14423875 14816795)) (.spT (.lf 13274577 13274577) (.lf 14395758 14788679))) (.lf 19896924 19896924))) (.spC (.spT (.lf 25259313 25259313) (.lf 27511080 28292044)) (.spT (.lf 25182825 25182825) (.lf 27430599 28211563)))) (.spT (.spC (.spT (.spC (.spT (.lf 13244773 13244773) (.lf 14360605 14753541)) (.spT (.lf 13215150 13215150) (.lf 14332612 14725547))) (.lf 19828510 19828510)) (.spT (.spC (.spT (.lf 13185707 13185707) (.lf 14304564 14699081)) (.spT (.lf 13156442 13156442) (.lf 14276679 14671197))) (.lf 19760979 19760979))) (.spC (.spT (.lf 25107367 25107367) (.lf 27350288 28130236)) (.spT (.lf 25032921 25032921) (.lf 27270316 28050265)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13127355 13127355) (.lf 14239514 14633072)) (.spT (.lf 13098443 13098443) (.lf 14218676 14612234))) (.lf 19694316 19694316)) (.spT (.spC (.spT (.lf 13069704 13069704) (.lf 14184000 14577841)) (.spT (.lf 13041138 13041138) (.lf 14156324 14550164))) (.lf 19628505 19628505))) (.spC (.spT (.lf 24959468 24959468) (.lf 27202276 27982337)) (.spT (.lf 24886990 24886990) (.lf 27122776 27902836)))) (.spT (.spC (.spT (.spC (.spT (.lf 13012742 13012742) (.lf 14121821 14509958)) (.spT (.lf 12984515 12984515) (.lf 14094293 14482430))) (.lf 19563531 19563531)) (.spT (.spC (.spT (.lf 12956456 12956456) (.lf 14066872 14455317)) (.spT (.lf 12928563 12928563) (.lf 14039451 14427896))) (.lf 19499380 19499380))) (.spC (.spT (.lf 24815471 24815471) (.lf 27046505 27825541)) (.spT (.lf 24744892 24744892) (.lf 26980570 27759607))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12900835 12900835) (.lf 14012089 14401777)) (.spT (.lf 12873270 12873270) (.lf 13984761 14374450))) (.lf 19436035 19436035)) (.spT (.spC (.spT (.lf 12845866 12845866) (.lf 13957514 14347508)) (.spT (.lf 12818623 12818623) (.lf 13930293 14320287))) (.lf 19373484 19373484))) (.spC (.spT (.lf 24675237 24675237) (.lf 26904904 27682925)) (.spT (.lf 24606491 24606491) (.lf 26826158 27604179)))) (.spT (.spC (.spT (.spC (.spT (.lf 12791539 12791539) (.lf 13903092 14292970)) (.spT (.lf 12764613 12764613) (.lf 13869165 14259044))) (.lf 19311712 19311712)) (.spT (.spC (.spT (.lf 12737842 12737842) (.lf 13848889 14239044)) (.spT (.lf 12711227 12711227) (.lf 13821853 14212009))) (.lf 19250706 19250706))) (.spC (.spT (.lf 24538636 24538636) (.lf 26760767 27537873)) (.spT (.lf 24471658 24471658) (.lf 26695528 27472634)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12684765 12684765) (.lf 13794911 14183753)) (.spT (.lf 12658455 12658455) (.lf 13761248 14150090))) (.lf 18894911 19418154)) (.spT (.spC (.spT (.lf 12632296 12632296) (.lf 13741070 14130119)) (.spT (.lf 12606287 12606287) (.lf 13707506 14089843))) (.lf 18839555 19362611))) (.spC (.spT (.lf 24405541 24405541) (.lf 26617371 27396032)) (.spT (.lf 24340271 24340271) (.lf 26552514 27331175)))) (.spT (.spC (.spT (.spC (.spT (.lf 12580426 12580426) (.lf 13680864 14064387)) (.spT (.lf 12554712 12554712) (.lf 13654118 14037640))) (.spC (.lf 18829577 19353271) (.lf 18829577 19353271))) (.spT (.spC (.spT (.lf 12529144 12529144) (.lf 13627394 14011179)) (.spT (.lf 12503721 12503721) (.lf 13607403 13991188))) (.spC (.lf 18765155 19288632) (.lf 18765155 19288632)))) (.spC (.spT (.lf 24275833 24275833) (.lf 26490687 27268370)) (.spT (.lf 24212213 24212213) (.lf 26426107 27203790))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12478441 12478441) (.lf 13582557 13967477)) (.spT (.lf 12453303 12453303) (.lf 13556106 13941026))) (.spC (.lf 18708072 19232198) (.lf 18708072 19232198))) (.spT (.spC (.spT (.lf 12428306 12428306) (.lf 13529616 13914759)) (.spT (.lf 12403449 12403449) (.lf 13503243 13888386))) (.spC (.lf 18653317 19177258) (.lf 18653317 19177258)))) (.spC (.spT (.lf 24149397 24149397) (.lf 26351671 27128380)) (.spT (.lf 24087371 24087371) (.lf 26287368 27064077)))) (.spT (.spC (.spT (.spC (.spT (.lf 12378730 12378730) (.lf 13481667 13861312)) (.spT (.lf 12354149 12354149) (.lf 13455400 13835044))) (.spC (.lf 18578155 19102606) (.lf 18578155 19102606))) (.spT (.spC (.spT (.lf 12329705 12329705) (.lf 13422604 13801233)) (.spT (.lf 12305395 12305395) (.lf 13402961 13781590))) (.spC (.lf 18523833 19040297) (.lf 18523833 19040297)))) (.spC (.spT (.lf 24026123 24026123) (.lf 26223339 26999161)) (.spT (.lf 23965639 23965639) (.lf 29142576 29142576)))))) = true) :=
  ⟨c4_B0c_sub_88, c4_B0c_sub_89, c4_B0c_sub_90⟩

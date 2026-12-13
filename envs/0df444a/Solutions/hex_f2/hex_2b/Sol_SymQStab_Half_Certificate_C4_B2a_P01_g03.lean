-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:13.089121+00:00
-- url     : https://prove2.me/submissions/da9d5d35-3914-4951-a4d5-72d5f9542699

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

private theorem c4_B2a_sub_33_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10458138 10458138) (.lf 10937150 12402542)) (.spT (.lf 10440438 10440438) (.lf 10915747 12381138))) (.lf 16628815 16628815)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10422818 10422818) (.lf 10899767 12363543)) (.spT (.lf 10405278 10405278) (.lf 10883746 12347522))) (.lf 16597895 16597895)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21572445 21572445) (.lf 22448303 25531996)) (.spT (.lf 21544980 21544980) (.lf 22426403 25510095))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10387817 10387817) (.lf 10870884 12336721)) (.spT (.lf 10370434 10370434) (.lf 10855052 12310335))) (.lf 16567283 16567283)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10353129 10353129) (.lf 10844292 12283381)) (.spT (.lf 10335901 10335901) (.lf 10823235 12272853))) (.lf 16536974 16536974)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21517817 21517817) (.lf 22404502 25471447)) (.spT (.lf 21490950 21490950) (.lf 22393578 25449600))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10318750 10318750) (.lf 10812676 12258714)) (.spT (.lf 10301676 10301676) (.lf 10791660 12237698))) (.lf 16506966 16506966)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10284677 10284677) (.lf 10780905 12217401)) (.spT (.lf 10267753 10267753) (.lf 10759951 12196446))) (.lf 16477252 16477252)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p8 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21464375 21464375) (.lf 22360700 25414551)) (.spT (.lf 21438090 21438090) (.lf 22338927 25392778))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p9 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10250905 10250905) (.lf 10745928 12186167)) (.spT (.lf 10234130 10234130) (.lf 10730233 12165240))) (.lf 16447831 16447831)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p10 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10217430 10217430) (.lf 10719841 12150231)) (.spT (.lf 10200803 10200803) (.lf 10704176 12129345))) (.lf 16418697 16418697)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_33_p11 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21412089 21412089) (.lf 22317048 25362892)) (.spT (.lf 21386368 21386368) (.lf 22306189 25341172))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_33 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10458138 10458138) (.lf 10937150 12402542)) (.spT (.lf 10440438 10440438) (.lf 10915747 12381138))) (.lf 16628815 16628815)) (.spT (.spC (.spT (.lf 10422818 10422818) (.lf 10899767 12363543)) (.spT (.lf 10405278 10405278) (.lf 10883746 12347522))) (.lf 16597895 16597895))) (.spC (.spT (.lf 21572445 21572445) (.lf 22448303 25531996)) (.spT (.lf 21544980 21544980) (.lf 22426403 25510095)))) (.spT (.spC (.spT (.spC (.spT (.lf 10387817 10387817) (.lf 10870884 12336721)) (.spT (.lf 10370434 10370434) (.lf 10855052 12310335))) (.lf 16567283 16567283)) (.spT (.spC (.spT (.lf 10353129 10353129) (.lf 10844292 12283381)) (.spT (.lf 10335901 10335901) (.lf 10823235 12272853))) (.lf 16536974 16536974))) (.spC (.spT (.lf 21517817 21517817) (.lf 22404502 25471447)) (.spT (.lf 21490950 21490950) (.lf 22393578 25449600))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10318750 10318750) (.lf 10812676 12258714)) (.spT (.lf 10301676 10301676) (.lf 10791660 12237698))) (.lf 16506966 16506966)) (.spT (.spC (.spT (.lf 10284677 10284677) (.lf 10780905 12217401)) (.spT (.lf 10267753 10267753) (.lf 10759951 12196446))) (.lf 16477252 16477252))) (.spC (.spT (.lf 21464375 21464375) (.lf 22360700 25414551)) (.spT (.lf 21438090 21438090) (.lf 22338927 25392778)))) (.spT (.spC (.spT (.spC (.spT (.lf 10250905 10250905) (.lf 10745928 12186167)) (.spT (.lf 10234130 10234130) (.lf 10730233 12165240))) (.lf 16447831 16447831)) (.spT (.spC (.spT (.lf 10217430 10217430) (.lf 10719841 12150231)) (.spT (.lf 10200803 10200803) (.lf 10704176 12129345))) (.lf 16418697 16418697))) (.spC (.spT (.lf 21412089 21412089) (.lf 22317048 25362892)) (.spT (.lf 21386368 21386368) (.lf 22306189 25341172)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩) (by decide +kernel) c4_B2a_sub_33_p0 c4_B2a_sub_33_p1) c4_B2a_sub_33_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩) (by decide +kernel) c4_B2a_sub_33_p3 c4_B2a_sub_33_p4) c4_B2a_sub_33_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩) (by decide +kernel) c4_B2a_sub_33_p6 c4_B2a_sub_33_p7) c4_B2a_sub_33_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩) (by decide +kernel) c4_B2a_sub_33_p9 c4_B2a_sub_33_p10) c4_B2a_sub_33_p11)))

private theorem c4_B2a_sub_34_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10184248 10184248) (.lf 10689560 12111291)) (.spT (.lf 10167766 10167766) (.lf 10673932 12095663))) (.lf 16389846 16389846)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10151356 10151356) (.lf 10658240 12079594)) (.spT (.lf 10135017 10135017) (.lf 10642650 12058808))) (.lf 16361276 16361276)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21360925 21360925) (.lf 22273658 25313803)) (.spT (.lf 21335755 21335755) (.lf 22251864 25292009))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10118749 10118749) (.lf 10627819 12044250)) (.spT (.lf 10102552 10102552) (.lf 10617456 12028705))) (.lf 16332982 16332982)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10086425 10086425) (.lf 10601931 12011240)) (.spT (.lf 10070367 10070367) (.lf 10591577 11990533))) (.lf 16304961 16304961)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21310854 21310854) (.lf 22230261 25245127)) (.spT (.lf 21286220 21286220) (.lf 22219396 25234262))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10054378 10054378) (.lf 10576027 11972467)) (.spT (.lf 10038458 10038458) (.lf 10555350 11962129))) (.lf 16277209 16277209)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10022606 10022606) (.lf 10545103 11940218)) (.spT (.lf 10006822 10006822) (.lf 10534795 11929910))) (.lf 16249722 16249722)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p8 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21261848 21261848) (.lf 22197665 25204647)) (.spT (.lf 21237735 21237735) (.lf 22175988 25172131))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p9 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9991106 9991106) (.lf 10514249 11908269)) (.spT (.lf 9975456 9975456) (.lf 10498817 11892837))) (.lf 16222498 16222498)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p10 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9959873 9959873) (.lf 10488567 11873081)) (.spT (.lf 9944356 9944356) (.lf 10473173 11857687))) (.lf 16195532 16195532)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_34_p11 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21213878 21213878) (.lf 22154363 25153463)) (.spT (.lf 21190272 21190272) (.lf 22143551 25131839))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_34 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10184248 10184248) (.lf 10689560 12111291)) (.spT (.lf 10167766 10167766) (.lf 10673932 12095663))) (.lf 16389846 16389846)) (.spT (.spC (.spT (.lf 10151356 10151356) (.lf 10658240 12079594)) (.spT (.lf 10135017 10135017) (.lf 10642650 12058808))) (.lf 16361276 16361276))) (.spC (.spT (.lf 21360925 21360925) (.lf 22273658 25313803)) (.spT (.lf 21335755 21335755) (.lf 22251864 25292009)))) (.spT (.spC (.spT (.spC (.spT (.lf 10118749 10118749) (.lf 10627819 12044250)) (.spT (.lf 10102552 10102552) (.lf 10617456 12028705))) (.lf 16332982 16332982)) (.spT (.spC (.spT (.lf 10086425 10086425) (.lf 10601931 12011240)) (.spT (.lf 10070367 10070367) (.lf 10591577 11990533))) (.lf 16304961 16304961))) (.spC (.spT (.lf 21310854 21310854) (.lf 22230261 25245127)) (.spT (.lf 21286220 21286220) (.lf 22219396 25234262))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10054378 10054378) (.lf 10576027 11972467)) (.spT (.lf 10038458 10038458) (.lf 10555350 11962129))) (.lf 16277209 16277209)) (.spT (.spC (.spT (.lf 10022606 10022606) (.lf 10545103 11940218)) (.spT (.lf 10006822 10006822) (.lf 10534795 11929910))) (.lf 16249722 16249722))) (.spC (.spT (.lf 21261848 21261848) (.lf 22197665 25204647)) (.spT (.lf 21237735 21237735) (.lf 22175988 25172131)))) (.spT (.spC (.spT (.spC (.spT (.lf 9991106 9991106) (.lf 10514249 11908269)) (.spT (.lf 9975456 9975456) (.lf 10498817 11892837))) (.lf 16222498 16222498)) (.spT (.spC (.spT (.lf 9959873 9959873) (.lf 10488567 11873081)) (.spT (.lf 9944356 9944356) (.lf 10473173 11857687))) (.lf 16195532 16195532))) (.spC (.spT (.lf 21213878 21213878) (.lf 22154363 25153463)) (.spT (.lf 21190272 21190272) (.lf 22143551 25131839)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩) (by decide +kernel) c4_B2a_sub_34_p0 c4_B2a_sub_34_p1) c4_B2a_sub_34_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩) (by decide +kernel) c4_B2a_sub_34_p3 c4_B2a_sub_34_p4) c4_B2a_sub_34_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩) (by decide +kernel) c4_B2a_sub_34_p6 c4_B2a_sub_34_p7) c4_B2a_sub_34_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩) (by decide +kernel) c4_B2a_sub_34_p9 c4_B2a_sub_34_p10) c4_B2a_sub_34_p11)))

private theorem c4_B2a_sub_35_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9928904 9928904) (.lf 10458008 11842718)) (.spT (.lf 9913518 9913518) (.lf 10447765 11827353))) (.lf 16168821 16168821)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9898197 9898197) (.lf 10438710 11803481)) (.spT (.lf 9882940 9882940) (.lf 10418362 11793307))) (.lf 16142363 16142363)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21166916 21166916) (.lf 22122157 25108547)) (.spT (.lf 21143805 21143805) (.lf 22100595 25076205))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9867747 9867747) (.lf 10408929 11780603)) (.spT (.lf 9852617 9852617) (.lf 10388717 11760392))) (.lf 16116154 16116154)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9837551 9837551) (.lf 10383429 11745803)) (.spT (.lf 9822548 9822548) (.lf 10363267 11725641))) (.lf 16090190 16090190)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21120937 21120937) (.lf 22089709 25068252)) (.spT (.lf 21098309 21098309) (.lf 22068200 25035988))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9807607 9807607) (.lf 10358200 11715686)) (.spT (.lf 9792728 9792728) (.lf 10338068 11695554))) (.lf 16064469 16064469)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9777911 9777911) (.lf 10327548 11685744)) (.spT (.lf 9763155 9763155) (.lf 10312427 11665583))) (.lf 16038987 16038987)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p8 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21075916 21075916) (.lf 22057262 25017228)) (.spT (.lf 21053757 21053757) (.lf 22035805 24995772))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p9 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9748459 9748459) (.lf 10297868 11650566)) (.spT (.lf 9733825 9733825) (.lf 10287812 11635481))) (.lf 16013742 16013742)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p10 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9719250 9719250) (.lf 10272835 11621118)) (.spT (.lf 9704735 9704735) (.lf 10262798 11606063))) (.lf 15988731 15988731)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_35_p11 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21031828 21031828) (.lf 22010070 24968302)) (.spT (.lf 21010127 21010127) (.lf 21988534 24946766))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_35 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9928904 9928904) (.lf 10458008 11842718)) (.spT (.lf 9913518 9913518) (.lf 10447765 11827353))) (.lf 16168821 16168821)) (.spT (.spC (.spT (.lf 9898197 9898197) (.lf 10438710 11803481)) (.spT (.lf 9882940 9882940) (.lf 10418362 11793307))) (.lf 16142363 16142363))) (.spC (.spT (.lf 21166916 21166916) (.lf 22122157 25108547)) (.spT (.lf 21143805 21143805) (.lf 22100595 25076205)))) (.spT (.spC (.spT (.spC (.spT (.lf 9867747 9867747) (.lf 10408929 11780603)) (.spT (.lf 9852617 9852617) (.lf 10388717 11760392))) (.lf 16116154 16116154)) (.spT (.spC (.spT (.lf 9837551 9837551) (.lf 10383429 11745803)) (.spT (.lf 9822548 9822548) (.lf 10363267 11725641))) (.lf 16090190 16090190))) (.spC (.spT (.lf 21120937 21120937) (.lf 22089709 25068252)) (.spT (.lf 21098309 21098309) (.lf 22068200 25035988))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9807607 9807607) (.lf 10358200 11715686)) (.spT (.lf 9792728 9792728) (.lf 10338068 11695554))) (.lf 16064469 16064469)) (.spT (.spC (.spT (.lf 9777911 9777911) (.lf 10327548 11685744)) (.spT (.lf 9763155 9763155) (.lf 10312427 11665583))) (.lf 16038987 16038987))) (.spC (.spT (.lf 21075916 21075916) (.lf 22057262 25017228)) (.spT (.lf 21053757 21053757) (.lf 22035805 24995772)))) (.spT (.spC (.spT (.spC (.spT (.lf 9748459 9748459) (.lf 10297868 11650566)) (.spT (.lf 9733825 9733825) (.lf 10287812 11635481))) (.lf 16013742 16013742)) (.spT (.spC (.spT (.lf 9719250 9719250) (.lf 10272835 11621118)) (.spT (.lf 9704735 9704735) (.lf 10262798 11606063))) (.lf 15988731 15988731))) (.spC (.spT (.lf 21031828 21031828) (.lf 22010070 24968302)) (.spT (.lf 21010127 21010127) (.lf 21988534 24946766)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩) (by decide +kernel) c4_B2a_sub_35_p0 c4_B2a_sub_35_p1) c4_B2a_sub_35_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩) (by decide +kernel) c4_B2a_sub_35_p3 c4_B2a_sub_35_p4) c4_B2a_sub_35_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩) (by decide +kernel) c4_B2a_sub_35_p6 c4_B2a_sub_35_p7) c4_B2a_sub_35_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩) (by decide +kernel) c4_B2a_sub_35_p9 c4_B2a_sub_35_p10) c4_B2a_sub_35_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10458138 10458138) (.lf 10937150 12402542)) (.spT (.lf 10440438 10440438) (.lf 10915747 12381138))) (.lf 16628815 16628815)) (.spT (.spC (.spT (.lf 10422818 10422818) (.lf 10899767 12363543)) (.spT (.lf 10405278 10405278) (.lf 10883746 12347522))) (.lf 16597895 16597895))) (.spC (.spT (.lf 21572445 21572445) (.lf 22448303 25531996)) (.spT (.lf 21544980 21544980) (.lf 22426403 25510095)))) (.spT (.spC (.spT (.spC (.spT (.lf 10387817 10387817) (.lf 10870884 12336721)) (.spT (.lf 10370434 10370434) (.lf 10855052 12310335))) (.lf 16567283 16567283)) (.spT (.spC (.spT (.lf 10353129 10353129) (.lf 10844292 12283381)) (.spT (.lf 10335901 10335901) (.lf 10823235 12272853))) (.lf 16536974 16536974))) (.spC (.spT (.lf 21517817 21517817) (.lf 22404502 25471447)) (.spT (.lf 21490950 21490950) (.lf 22393578 25449600))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10318750 10318750) (.lf 10812676 12258714)) (.spT (.lf 10301676 10301676) (.lf 10791660 12237698))) (.lf 16506966 16506966)) (.spT (.spC (.spT (.lf 10284677 10284677) (.lf 10780905 12217401)) (.spT (.lf 10267753 10267753) (.lf 10759951 12196446))) (.lf 16477252 16477252))) (.spC (.spT (.lf 21464375 21464375) (.lf 22360700 25414551)) (.spT (.lf 21438090 21438090) (.lf 22338927 25392778)))) (.spT (.spC (.spT (.spC (.spT (.lf 10250905 10250905) (.lf 10745928 12186167)) (.spT (.lf 10234130 10234130) (.lf 10730233 12165240))) (.lf 16447831 16447831)) (.spT (.spC (.spT (.lf 10217430 10217430) (.lf 10719841 12150231)) (.spT (.lf 10200803 10200803) (.lf 10704176 12129345))) (.lf 16418697 16418697))) (.spC (.spT (.lf 21412089 21412089) (.lf 22317048 25362892)) (.spT (.lf 21386368 21386368) (.lf 22306189 25341172)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10184248 10184248) (.lf 10689560 12111291)) (.spT (.lf 10167766 10167766) (.lf 10673932 12095663))) (.lf 16389846 16389846)) (.spT (.spC (.spT (.lf 10151356 10151356) (.lf 10658240 12079594)) (.spT (.lf 10135017 10135017) (.lf 10642650 12058808))) (.lf 16361276 16361276))) (.spC (.spT (.lf 21360925 21360925) (.lf 22273658 25313803)) (.spT (.lf 21335755 21335755) (.lf 22251864 25292009)))) (.spT (.spC (.spT (.spC (.spT (.lf 10118749 10118749) (.lf 10627819 12044250)) (.spT (.lf 10102552 10102552) (.lf 10617456 12028705))) (.lf 16332982 16332982)) (.spT (.spC (.spT (.lf 10086425 10086425) (.lf 10601931 12011240)) (.spT (.lf 10070367 10070367) (.lf 10591577 11990533))) (.lf 16304961 16304961))) (.spC (.spT (.lf 21310854 21310854) (.lf 22230261 25245127)) (.spT (.lf 21286220 21286220) (.lf 22219396 25234262))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10054378 10054378) (.lf 10576027 11972467)) (.spT (.lf 10038458 10038458) (.lf 10555350 11962129))) (.lf 16277209 16277209)) (.spT (.spC (.spT (.lf 10022606 10022606) (.lf 10545103 11940218)) (.spT (.lf 10006822 10006822) (.lf 10534795 11929910))) (.lf 16249722 16249722))) (.spC (.spT (.lf 21261848 21261848) (.lf 22197665 25204647)) (.spT (.lf 21237735 21237735) (.lf 22175988 25172131)))) (.spT (.spC (.spT (.spC (.spT (.lf 9991106 9991106) (.lf 10514249 11908269)) (.spT (.lf 9975456 9975456) (.lf 10498817 11892837))) (.lf 16222498 16222498)) (.spT (.spC (.spT (.lf 9959873 9959873) (.lf 10488567 11873081)) (.spT (.lf 9944356 9944356) (.lf 10473173 11857687))) (.lf 16195532 16195532))) (.spC (.spT (.lf 21213878 21213878) (.lf 22154363 25153463)) (.spT (.lf 21190272 21190272) (.lf 22143551 25131839)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9928904 9928904) (.lf 10458008 11842718)) (.spT (.lf 9913518 9913518) (.lf 10447765 11827353))) (.lf 16168821 16168821)) (.spT (.spC (.spT (.lf 9898197 9898197) (.lf 10438710 11803481)) (.spT (.lf 9882940 9882940) (.lf 10418362 11793307))) (.lf 16142363 16142363))) (.spC (.spT (.lf 21166916 21166916) (.lf 22122157 25108547)) (.spT (.lf 21143805 21143805) (.lf 22100595 25076205)))) (.spT (.spC (.spT (.spC (.spT (.lf 9867747 9867747) (.lf 10408929 11780603)) (.spT (.lf 9852617 9852617) (.lf 10388717 11760392))) (.lf 16116154 16116154)) (.spT (.spC (.spT (.lf 9837551 9837551) (.lf 10383429 11745803)) (.spT (.lf 9822548 9822548) (.lf 10363267 11725641))) (.lf 16090190 16090190))) (.spC (.spT (.lf 21120937 21120937) (.lf 22089709 25068252)) (.spT (.lf 21098309 21098309) (.lf 22068200 25035988))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9807607 9807607) (.lf 10358200 11715686)) (.spT (.lf 9792728 9792728) (.lf 10338068 11695554))) (.lf 16064469 16064469)) (.spT (.spC (.spT (.lf 9777911 9777911) (.lf 10327548 11685744)) (.spT (.lf 9763155 9763155) (.lf 10312427 11665583))) (.lf 16038987 16038987))) (.spC (.spT (.lf 21075916 21075916) (.lf 22057262 25017228)) (.spT (.lf 21053757 21053757) (.lf 22035805 24995772)))) (.spT (.spC (.spT (.spC (.spT (.lf 9748459 9748459) (.lf 10297868 11650566)) (.spT (.lf 9733825 9733825) (.lf 10287812 11635481))) (.lf 16013742 16013742)) (.spT (.spC (.spT (.lf 9719250 9719250) (.lf 10272835 11621118)) (.spT (.lf 9704735 9704735) (.lf 10262798 11606063))) (.lf 15988731 15988731))) (.spC (.spT (.lf 21031828 21031828) (.lf 22010070 24968302)) (.spT (.lf 21010127 21010127) (.lf 21988534 24946766)))))) = true) :=
  ⟨c4_B2a_sub_33, c4_B2a_sub_34, c4_B2a_sub_35⟩

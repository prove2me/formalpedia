-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:10:06.880833+00:00
-- url     : https://prove2.me/submissions/11d02064-761f-4e27-9520-3609a05ef7db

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_59_p0 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12829437 19524958) (.lf 14861249 22659752)) (.spT (.lf 12810608 19478664) (.lf 14839437 22608858))) (.lf 18964800 28913035)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p1 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12790567 19437756) (.lf 14816222 22563052)) (.spT (.lf 12720281 19397479) (.lf 14801781 22519730))) (.lf 18927796 28820523)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p2 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12701654 19348516) (.lf 14780106 22466195)) (.spT (.lf 12695461 19306798) (.lf 14772900 22422957))) (.lf 18890863 28709726)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p3 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12676882 19269856) (.lf 14751281 22381454)) (.spT (.lf 12658330 19224039) (.lf 14729694 22331084))) (.lf 18863218 28617576)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p4 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12646062 19180434) (.lf 14715418 22284467)) (.spT (.lf 12633712 19140353) (.lf 14701047 22241355))) (.lf 18835734 28525873)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p5 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12609061 19100624) (.lf 14672362 22195575)) (.spT (.lf 12596736 19060622) (.lf 14658020 22152548))) (.lf 18798982 28424804)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p6 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12584422 19030086) (.lf 14643691 22118989)) (.spT (.lf 12572109 18975794) (.lf 14629363 22061675))) (.lf 18780605 28342128)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p7 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12559867 18928042) (.lf 14615118 22010918)) (.spT (.lf 12535288 18891173) (.lf 14586517 21968017))) (.lf 18743960 28250515)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p8 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12528897 18852510) (.lf 14579080 21927784)) (.spT (.lf 12516625 18812684) (.lf 14564800 21884947))) (.lf 18716054 28158092)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p9 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12494623 18778131) (.lf 14539198 21844994)) (.spT (.lf 12482493 18738762) (.lf 14525082 21802646))) (.lf 18688651 28066750)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p10 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12470244 18705091) (.lf 14510829 21765969)) (.spT (.lf 12458137 18665798) (.lf 14496741 21723705))) (.lf 18652186 27975585)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p11 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12445982 18621142) (.lf 14482598 21676065)) (.spT (.lf 12427840 18583372) (.lf 14461486 21633842))) (.lf 18633988 27893698)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p12 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12302745 18443012) (.lf 14447260 21603350)) (.spT (.lf 12290777 18403925) (.lf 14433206 21561188))) (.lf 18606604 27811844)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p13 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12272782 18368990) (.lf 14412074 21521632)) (.spT (.lf 12266807 18328426) (.lf 14405058 21479532))) (.lf 18579361 27721036)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p14 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12248917 18292806) (.lf 14384049 21439317)) (.spT (.lf 12236978 18253814) (.lf 14370029 21397258))) (.lf 18561306 27639707)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_59_p15 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12225031 18221582) (.lf 14355999 21361957)) (.spT (.lf 12213110 18182648) (.lf 14342000 21319960))) (.lf 18534143 27567272)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_59 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12829437 19524958) (.lf 14861249 22659752)) (.spT (.lf 12810608 19478664) (.lf 14839437 22608858))) (.lf 18964800 28913035)) (.spT (.spC (.spT (.lf 12790567 19437756) (.lf 14816222 22563052)) (.spT (.lf 12720281 19397479) (.lf 14801781 22519730))) (.lf 18927796 28820523))) (.spC (.spT (.spC (.spT (.lf 12701654 19348516) (.lf 14780106 22466195)) (.spT (.lf 12695461 19306798) (.lf 14772900 22422957))) (.lf 18890863 28709726)) (.spT (.spC (.spT (.lf 12676882 19269856) (.lf 14751281 22381454)) (.spT (.lf 12658330 19224039) (.lf 14729694 22331084))) (.lf 18863218 28617576)))) (.spC (.spC (.spT (.spC (.spT (.lf 12646062 19180434) (.lf 14715418 22284467)) (.spT (.lf 12633712 19140353) (.lf 14701047 22241355))) (.lf 18835734 28525873)) (.spT (.spC (.spT (.lf 12609061 19100624) (.lf 14672362 22195575)) (.spT (.lf 12596736 19060622) (.lf 14658020 22152548))) (.lf 18798982 28424804))) (.spC (.spT (.spC (.spT (.lf 12584422 19030086) (.lf 14643691 22118989)) (.spT (.lf 12572109 18975794) (.lf 14629363 22061675))) (.lf 18780605 28342128)) (.spT (.spC (.spT (.lf 12559867 18928042) (.lf 14615118 22010918)) (.spT (.lf 12535288 18891173) (.lf 14586517 21968017))) (.lf 18743960 28250515))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12528897 18852510) (.lf 14579080 21927784)) (.spT (.lf 12516625 18812684) (.lf 14564800 21884947))) (.lf 18716054 28158092)) (.spT (.spC (.spT (.lf 12494623 18778131) (.lf 14539198 21844994)) (.spT (.lf 12482493 18738762) (.lf 14525082 21802646))) (.lf 18688651 28066750))) (.spC (.spT (.spC (.spT (.lf 12470244 18705091) (.lf 14510829 21765969)) (.spT (.lf 12458137 18665798) (.lf 14496741 21723705))) (.lf 18652186 27975585)) (.spT (.spC (.spT (.lf 12445982 18621142) (.lf 14482598 21676065)) (.spT (.lf 12427840 18583372) (.lf 14461486 21633842))) (.lf 18633988 27893698)))) (.spC (.spC (.spT (.spC (.spT (.lf 12302745 18443012) (.lf 14447260 21603350)) (.spT (.lf 12290777 18403925) (.lf 14433206 21561188))) (.lf 18606604 27811844)) (.spT (.spC (.spT (.lf 12272782 18368990) (.lf 14412074 21521632)) (.spT (.lf 12266807 18328426) (.lf 14405058 21479532))) (.lf 18579361 27721036))) (.spC (.spT (.spC (.spT (.lf 12248917 18292806) (.lf 14384049 21439317)) (.spT (.lf 12236978 18253814) (.lf 14370029 21397258))) (.lf 18561306 27639707)) (.spT (.spC (.spT (.lf 12225031 18221582) (.lf 14355999 21361957)) (.spT (.lf 12213110 18182648) (.lf 14342000 21319960))) (.lf 18534143 27567272)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B12_sub_59_p0 c4_B12_sub_59_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B12_sub_59_p2 c4_B12_sub_59_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B12_sub_59_p4 c4_B12_sub_59_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B12_sub_59_p6 c4_B12_sub_59_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B12_sub_59_p8 c4_B12_sub_59_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B12_sub_59_p10 c4_B12_sub_59_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B12_sub_59_p12 c4_B12_sub_59_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B12_sub_59_p14 c4_B12_sub_59_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12829437 19524958) (.lf 14861249 22659752)) (.spT (.lf 12810608 19478664) (.lf 14839437 22608858))) (.lf 18964800 28913035)) (.spT (.spC (.spT (.lf 12790567 19437756) (.lf 14816222 22563052)) (.spT (.lf 12720281 19397479) (.lf 14801781 22519730))) (.lf 18927796 28820523))) (.spC (.spT (.spC (.spT (.lf 12701654 19348516) (.lf 14780106 22466195)) (.spT (.lf 12695461 19306798) (.lf 14772900 22422957))) (.lf 18890863 28709726)) (.spT (.spC (.spT (.lf 12676882 19269856) (.lf 14751281 22381454)) (.spT (.lf 12658330 19224039) (.lf 14729694 22331084))) (.lf 18863218 28617576)))) (.spC (.spC (.spT (.spC (.spT (.lf 12646062 19180434) (.lf 14715418 22284467)) (.spT (.lf 12633712 19140353) (.lf 14701047 22241355))) (.lf 18835734 28525873)) (.spT (.spC (.spT (.lf 12609061 19100624) (.lf 14672362 22195575)) (.spT (.lf 12596736 19060622) (.lf 14658020 22152548))) (.lf 18798982 28424804))) (.spC (.spT (.spC (.spT (.lf 12584422 19030086) (.lf 14643691 22118989)) (.spT (.lf 12572109 18975794) (.lf 14629363 22061675))) (.lf 18780605 28342128)) (.spT (.spC (.spT (.lf 12559867 18928042) (.lf 14615118 22010918)) (.spT (.lf 12535288 18891173) (.lf 14586517 21968017))) (.lf 18743960 28250515))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12528897 18852510) (.lf 14579080 21927784)) (.spT (.lf 12516625 18812684) (.lf 14564800 21884947))) (.lf 18716054 28158092)) (.spT (.spC (.spT (.lf 12494623 18778131) (.lf 14539198 21844994)) (.spT (.lf 12482493 18738762) (.lf 14525082 21802646))) (.lf 18688651 28066750))) (.spC (.spT (.spC (.spT (.lf 12470244 18705091) (.lf 14510829 21765969)) (.spT (.lf 12458137 18665798) (.lf 14496741 21723705))) (.lf 18652186 27975585)) (.spT (.spC (.spT (.lf 12445982 18621142) (.lf 14482598 21676065)) (.spT (.lf 12427840 18583372) (.lf 14461486 21633842))) (.lf 18633988 27893698)))) (.spC (.spC (.spT (.spC (.spT (.lf 12302745 18443012) (.lf 14447260 21603350)) (.spT (.lf 12290777 18403925) (.lf 14433206 21561188))) (.lf 18606604 27811844)) (.spT (.spC (.spT (.lf 12272782 18368990) (.lf 14412074 21521632)) (.spT (.lf 12266807 18328426) (.lf 14405058 21479532))) (.lf 18579361 27721036))) (.spC (.spT (.spC (.spT (.lf 12248917 18292806) (.lf 14384049 21439317)) (.spT (.lf 12236978 18253814) (.lf 14370029 21397258))) (.lf 18561306 27639707)) (.spT (.spC (.spT (.lf 12225031 18221582) (.lf 14355999 21361957)) (.spT (.lf 12213110 18182648) (.lf 14342000 21319960))) (.lf 18534143 27567272)))))) = true) :=
  c4_B12_sub_59

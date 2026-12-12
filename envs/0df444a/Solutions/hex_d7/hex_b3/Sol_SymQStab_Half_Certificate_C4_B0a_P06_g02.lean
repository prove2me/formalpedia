-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P06_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:45:05.702979+00:00
-- url     : https://prove2.me/submissions/ad03372d-9ae1-4fb6-919f-b333b317bd6a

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

private theorem c4_B0a_sub_100_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13001666 13001666) (.lf 15609870 15609870)) (.spT (.lf 12973030 12973030) (.lf 15579569 15579569))) (.spC (.spT (.lf 18218075 18218075) (.lf 19462634 19576560)) (.spT (.lf 18186108 18186108) (.lf 19434153 19548078)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12944567 12944567) (.lf 15549455 15549455)) (.spT (.lf 12916274 12916274) (.lf 15519526 15519526))) (.spC (.spT (.lf 18154343 18154343) (.lf 19396426 19510283)) (.spT (.lf 18122779 18122779) (.lf 19368027 19481884)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24720491 24720491) (.lf 29935230 29935230)) (.spT (.lf 24648707 24648707) (.lf 29856844 29856844))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12888150 12888150) (.lf 15489782 15489782)) (.spT (.lf 12860194 12860194) (.lf 15460219 15460219))) (.spC (.spT (.lf 18091414 18091414) (.lf 19339554 19453608)) (.spT (.lf 18060245 18060245) (.lf 19301837 19415890)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12832403 12832403) (.lf 15430838 15430838)) (.spT (.lf 12804777 12804777) (.lf 15401635 15401635))) (.spC (.spT (.lf 18029272 18029272) (.lf 19273696 19387659)) (.spT (.lf 17998493 17998493) (.lf 19236125 19350088)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24577872 24577872) (.lf 29779526 29779526)) (.spT (.lf 24507969 24507969) (.lf 29703258 29703258))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12777315 12777315) (.lf 15372610 15372610)) (.spT (.lf 12750013 12750013) (.lf 15343761 15343761))) (.spC (.spT (.lf 17967905 17967905) (.lf 19205385 19318224)) (.spT (.lf 17937508 17937508) (.lf 19177280 19290118)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12722872 12722872) (.lf 15315086 15315086)) (.spT (.lf 12695890 12695890) (.lf 15286583 15286583))) (.spC (.spT (.lf 17907299 17907299) (.lf 19146737 19256994)) (.spT (.lf 17877277 17877277) (.lf 19118703 19228961)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24438982 24438982) (.lf 29628021 29628021)) (.spT (.lf 24370893 24370893) (.lf 29553796 29553796))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12669065 12669065) (.lf 15258253 15258253)) (.spT (.lf 12642397 12642397) (.lf 15230092 15230092))) (.spC (.spT (.lf 17847440 17847440) (.lf 19081398 19191792)) (.spT (.lf 17817786 17817786) (.lf 19053474 19163868)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12615883 12615883) (.lf 15202099 15202099)) (.spT (.lf 12589522 12589522) (.lf 15174273 15174273))) (.spC (.spT (.lf 17788315 17788315) (.lf 19025550 19135904)) (.spT (.lf 17759024 17759024) (.lf 18997708 19108062)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_100_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24303688 24303688) (.lf 29480567 29480567)) (.spT (.lf 24237352 24237352) (.lf 29408315 29408315))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_100 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13001666 13001666) (.lf 15609870 15609870)) (.spT (.lf 12973030 12973030) (.lf 15579569 15579569))) (.spC (.spT (.lf 18218075 18218075) (.lf 19462634 19576560)) (.spT (.lf 18186108 18186108) (.lf 19434153 19548078)))) (.spT (.spC (.spT (.lf 12944567 12944567) (.lf 15549455 15549455)) (.spT (.lf 12916274 12916274) (.lf 15519526 15519526))) (.spC (.spT (.lf 18154343 18154343) (.lf 19396426 19510283)) (.spT (.lf 18122779 18122779) (.lf 19368027 19481884))))) (.spC (.spT (.lf 24720491 24720491) (.lf 29935230 29935230)) (.spT (.lf 24648707 24648707) (.lf 29856844 29856844)))) (.spT (.spC (.spT (.spC (.spT (.lf 12888150 12888150) (.lf 15489782 15489782)) (.spT (.lf 12860194 12860194) (.lf 15460219 15460219))) (.spC (.spT (.lf 18091414 18091414) (.lf 19339554 19453608)) (.spT (.lf 18060245 18060245) (.lf 19301837 19415890)))) (.spT (.spC (.spT (.lf 12832403 12832403) (.lf 15430838 15430838)) (.spT (.lf 12804777 12804777) (.lf 15401635 15401635))) (.spC (.spT (.lf 18029272 18029272) (.lf 19273696 19387659)) (.spT (.lf 17998493 17998493) (.lf 19236125 19350088))))) (.spC (.spT (.lf 24577872 24577872) (.lf 29779526 29779526)) (.spT (.lf 24507969 24507969) (.lf 29703258 29703258))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12777315 12777315) (.lf 15372610 15372610)) (.spT (.lf 12750013 12750013) (.lf 15343761 15343761))) (.spC (.spT (.lf 17967905 17967905) (.lf 19205385 19318224)) (.spT (.lf 17937508 17937508) (.lf 19177280 19290118)))) (.spT (.spC (.spT (.lf 12722872 12722872) (.lf 15315086 15315086)) (.spT (.lf 12695890 12695890) (.lf 15286583 15286583))) (.spC (.spT (.lf 17907299 17907299) (.lf 19146737 19256994)) (.spT (.lf 17877277 17877277) (.lf 19118703 19228961))))) (.spC (.spT (.lf 24438982 24438982) (.lf 29628021 29628021)) (.spT (.lf 24370893 24370893) (.lf 29553796 29553796)))) (.spT (.spC (.spT (.spC (.spT (.lf 12669065 12669065) (.lf 15258253 15258253)) (.spT (.lf 12642397 12642397) (.lf 15230092 15230092))) (.spC (.spT (.lf 17847440 17847440) (.lf 19081398 19191792)) (.spT (.lf 17817786 17817786) (.lf 19053474 19163868)))) (.spT (.spC (.spT (.lf 12615883 12615883) (.lf 15202099 15202099)) (.spT (.lf 12589522 12589522) (.lf 15174273 15174273))) (.spC (.spT (.lf 17788315 17788315) (.lf 19025550 19135904)) (.spT (.lf 17759024 17759024) (.lf 18997708 19108062))))) (.spC (.spT (.lf 24303688 24303688) (.lf 29480567 29480567)) (.spT (.lf 24237352 24237352) (.lf 29408315 29408315)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩) (by decide +kernel) c4_B0a_sub_100_p0 c4_B0a_sub_100_p1) c4_B0a_sub_100_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩) (by decide +kernel) c4_B0a_sub_100_p3 c4_B0a_sub_100_p4) c4_B0a_sub_100_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩) (by decide +kernel) c4_B0a_sub_100_p6 c4_B0a_sub_100_p7) c4_B0a_sub_100_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩) (by decide +kernel) c4_B0a_sub_100_p9 c4_B0a_sub_100_p10) c4_B0a_sub_100_p11)))

private theorem c4_B0a_sub_101_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12563313 12563313) (.lf 15146613 15146613)) (.spT (.lf 12537256 12537256) (.lf 15119116 15119116))) (.spC (.spT (.lf 17729912 17729912) (.lf 18968154 19077890)) (.spT (.lf 17700977 17700977) (.lf 18940409 19050146)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12511347 12511347) (.lf 15091782 15091782)) (.spT (.lf 12485587 12485587) (.lf 15064610 15064610))) (.spC (.spT (.lf 17672218 17672218) (.lf 18907736 19016116)) (.spT (.lf 17643633 17643633) (.lf 18880053 18988433)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24171868 24171868) (.lf 29337024 29337024)) (.spT (.lf 24107223 24107223) (.lf 29266678 29266678))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12459974 12459974) (.lf 15037597 15037597)) (.spT (.lf 12434506 12434506) (.lf 15010743 15010743))) (.spC (.spT (.lf 17615221 17615221) (.lf 18852405 18960938)) (.spT (.lf 17586980 17586980) (.lf 18815620 18924153)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12409183 12409183) (.lf 14984046 14984046)) (.spT (.lf 12384003 12384003) (.lf 14957505 14957505))) (.spC (.spT (.lf 17558909 17558909) (.lf 18788085 18896579)) (.spT (.lf 17531007 17531007) (.lf 18760577 18869071)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24043401 24043401) (.lf 29197259 29197259)) (.spT (.lf 23980390 23980390) (.lf 29128753 29128753))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12358965 12358965) (.lf 14931118 14931118)) (.spT (.lf 12334067 12334067) (.lf 14904885 14904885))) (.spC (.spT (.lf 17503272 17503272) (.lf 18730344 18841150)) (.spT (.lf 17475702 17475702) (.lf 18702947 18813753)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12309310 12309310) (.lf 14878803 14878803)) (.spT (.lf 12284691 12284691) (.lf 14852872 14852872))) (.spC (.spT (.lf 17448296 17448296) (.lf 18679761 18787672)) (.spT (.lf 17421053 17421053) (.lf 18652398 18760309)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23918176 23918176) (.lf 29061143 29061143)) (.spT (.lf 23856744 23856744) (.lf 28994416 28994416))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12260209 12260209) (.lf 14827090 14827090)) (.spT (.lf 12235863 12235863) (.lf 14801457 14801457))) (.spC (.spT (.lf 17393972 17393972) (.lf 18625101 18738804)) (.spT (.lf 17367051 17367051) (.lf 18588742 18702444)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12211653 12211653) (.lf 14775971 14775971)) (.spT (.lf 12187576 12187576) (.lf 14750630 14750630))) (.spC (.spT (.lf 17340289 17340289) (.lf 18561579 18675228)) (.spT (.lf 17313684 17313684) (.lf 18534389 18648038)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_101_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23796082 23796082) (.lf 28928555 28928555)) (.spT (.lf 23736178 23736178) (.lf 28863547 28863547))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_101 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12563313 12563313) (.lf 15146613 15146613)) (.spT (.lf 12537256 12537256) (.lf 15119116 15119116))) (.spC (.spT (.lf 17729912 17729912) (.lf 18968154 19077890)) (.spT (.lf 17700977 17700977) (.lf 18940409 19050146)))) (.spT (.spC (.spT (.lf 12511347 12511347) (.lf 15091782 15091782)) (.spT (.lf 12485587 12485587) (.lf 15064610 15064610))) (.spC (.spT (.lf 17672218 17672218) (.lf 18907736 19016116)) (.spT (.lf 17643633 17643633) (.lf 18880053 18988433))))) (.spC (.spT (.lf 24171868 24171868) (.lf 29337024 29337024)) (.spT (.lf 24107223 24107223) (.lf 29266678 29266678)))) (.spT (.spC (.spT (.spC (.spT (.lf 12459974 12459974) (.lf 15037597 15037597)) (.spT (.lf 12434506 12434506) (.lf 15010743 15010743))) (.spC (.spT (.lf 17615221 17615221) (.lf 18852405 18960938)) (.spT (.lf 17586980 17586980) (.lf 18815620 18924153)))) (.spT (.spC (.spT (.lf 12409183 12409183) (.lf 14984046 14984046)) (.spT (.lf 12384003 12384003) (.lf 14957505 14957505))) (.spC (.spT (.lf 17558909 17558909) (.lf 18788085 18896579)) (.spT (.lf 17531007 17531007) (.lf 18760577 18869071))))) (.spC (.spT (.lf 24043401 24043401) (.lf 29197259 29197259)) (.spT (.lf 23980390 23980390) (.lf 29128753 29128753))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12358965 12358965) (.lf 14931118 14931118)) (.spT (.lf 12334067 12334067) (.lf 14904885 14904885))) (.spC (.spT (.lf 17503272 17503272) (.lf 18730344 18841150)) (.spT (.lf 17475702 17475702) (.lf 18702947 18813753)))) (.spT (.spC (.spT (.lf 12309310 12309310) (.lf 14878803 14878803)) (.spT (.lf 12284691 12284691) (.lf 14852872 14852872))) (.spC (.spT (.lf 17448296 17448296) (.lf 18679761 18787672)) (.spT (.lf 17421053 17421053) (.lf 18652398 18760309))))) (.spC (.spT (.lf 23918176 23918176) (.lf 29061143 29061143)) (.spT (.lf 23856744 23856744) (.lf 28994416 28994416)))) (.spT (.spC (.spT (.spC (.spT (.lf 12260209 12260209) (.lf 14827090 14827090)) (.spT (.lf 12235863 12235863) (.lf 14801457 14801457))) (.spC (.spT (.lf 17393972 17393972) (.lf 18625101 18738804)) (.spT (.lf 17367051 17367051) (.lf 18588742 18702444)))) (.spT (.spC (.spT (.lf 12211653 12211653) (.lf 14775971 14775971)) (.spT (.lf 12187576 12187576) (.lf 14750630 14750630))) (.spC (.spT (.lf 17340289 17340289) (.lf 18561579 18675228)) (.spT (.lf 17313684 17313684) (.lf 18534389 18648038))))) (.spC (.spT (.lf 23796082 23796082) (.lf 28928555 28928555)) (.spT (.lf 23736178 23736178) (.lf 28863547 28863547)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩) (by decide +kernel) c4_B0a_sub_101_p0 c4_B0a_sub_101_p1) c4_B0a_sub_101_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩) (by decide +kernel) c4_B0a_sub_101_p3 c4_B0a_sub_101_p4) c4_B0a_sub_101_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩) (by decide +kernel) c4_B0a_sub_101_p6 c4_B0a_sub_101_p7) c4_B0a_sub_101_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩) (by decide +kernel) c4_B0a_sub_101_p9 c4_B0a_sub_101_p10) c4_B0a_sub_101_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13001666 13001666) (.lf 15609870 15609870)) (.spT (.lf 12973030 12973030) (.lf 15579569 15579569))) (.spC (.spT (.lf 18218075 18218075) (.lf 19462634 19576560)) (.spT (.lf 18186108 18186108) (.lf 19434153 19548078)))) (.spT (.spC (.spT (.lf 12944567 12944567) (.lf 15549455 15549455)) (.spT (.lf 12916274 12916274) (.lf 15519526 15519526))) (.spC (.spT (.lf 18154343 18154343) (.lf 19396426 19510283)) (.spT (.lf 18122779 18122779) (.lf 19368027 19481884))))) (.spC (.spT (.lf 24720491 24720491) (.lf 29935230 29935230)) (.spT (.lf 24648707 24648707) (.lf 29856844 29856844)))) (.spT (.spC (.spT (.spC (.spT (.lf 12888150 12888150) (.lf 15489782 15489782)) (.spT (.lf 12860194 12860194) (.lf 15460219 15460219))) (.spC (.spT (.lf 18091414 18091414) (.lf 19339554 19453608)) (.spT (.lf 18060245 18060245) (.lf 19301837 19415890)))) (.spT (.spC (.spT (.lf 12832403 12832403) (.lf 15430838 15430838)) (.spT (.lf 12804777 12804777) (.lf 15401635 15401635))) (.spC (.spT (.lf 18029272 18029272) (.lf 19273696 19387659)) (.spT (.lf 17998493 17998493) (.lf 19236125 19350088))))) (.spC (.spT (.lf 24577872 24577872) (.lf 29779526 29779526)) (.spT (.lf 24507969 24507969) (.lf 29703258 29703258))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12777315 12777315) (.lf 15372610 15372610)) (.spT (.lf 12750013 12750013) (.lf 15343761 15343761))) (.spC (.spT (.lf 17967905 17967905) (.lf 19205385 19318224)) (.spT (.lf 17937508 17937508) (.lf 19177280 19290118)))) (.spT (.spC (.spT (.lf 12722872 12722872) (.lf 15315086 15315086)) (.spT (.lf 12695890 12695890) (.lf 15286583 15286583))) (.spC (.spT (.lf 17907299 17907299) (.lf 19146737 19256994)) (.spT (.lf 17877277 17877277) (.lf 19118703 19228961))))) (.spC (.spT (.lf 24438982 24438982) (.lf 29628021 29628021)) (.spT (.lf 24370893 24370893) (.lf 29553796 29553796)))) (.spT (.spC (.spT (.spC (.spT (.lf 12669065 12669065) (.lf 15258253 15258253)) (.spT (.lf 12642397 12642397) (.lf 15230092 15230092))) (.spC (.spT (.lf 17847440 17847440) (.lf 19081398 19191792)) (.spT (.lf 17817786 17817786) (.lf 19053474 19163868)))) (.spT (.spC (.spT (.lf 12615883 12615883) (.lf 15202099 15202099)) (.spT (.lf 12589522 12589522) (.lf 15174273 15174273))) (.spC (.spT (.lf 17788315 17788315) (.lf 19025550 19135904)) (.spT (.lf 17759024 17759024) (.lf 18997708 19108062))))) (.spC (.spT (.lf 24303688 24303688) (.lf 29480567 29480567)) (.spT (.lf 24237352 24237352) (.lf 29408315 29408315)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12563313 12563313) (.lf 15146613 15146613)) (.spT (.lf 12537256 12537256) (.lf 15119116 15119116))) (.spC (.spT (.lf 17729912 17729912) (.lf 18968154 19077890)) (.spT (.lf 17700977 17700977) (.lf 18940409 19050146)))) (.spT (.spC (.spT (.lf 12511347 12511347) (.lf 15091782 15091782)) (.spT (.lf 12485587 12485587) (.lf 15064610 15064610))) (.spC (.spT (.lf 17672218 17672218) (.lf 18907736 19016116)) (.spT (.lf 17643633 17643633) (.lf 18880053 18988433))))) (.spC (.spT (.lf 24171868 24171868) (.lf 29337024 29337024)) (.spT (.lf 24107223 24107223) (.lf 29266678 29266678)))) (.spT (.spC (.spT (.spC (.spT (.lf 12459974 12459974) (.lf 15037597 15037597)) (.spT (.lf 12434506 12434506) (.lf 15010743 15010743))) (.spC (.spT (.lf 17615221 17615221) (.lf 18852405 18960938)) (.spT (.lf 17586980 17586980) (.lf 18815620 18924153)))) (.spT (.spC (.spT (.lf 12409183 12409183) (.lf 14984046 14984046)) (.spT (.lf 12384003 12384003) (.lf 14957505 14957505))) (.spC (.spT (.lf 17558909 17558909) (.lf 18788085 18896579)) (.spT (.lf 17531007 17531007) (.lf 18760577 18869071))))) (.spC (.spT (.lf 24043401 24043401) (.lf 29197259 29197259)) (.spT (.lf 23980390 23980390) (.lf 29128753 29128753))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12358965 12358965) (.lf 14931118 14931118)) (.spT (.lf 12334067 12334067) (.lf 14904885 14904885))) (.spC (.spT (.lf 17503272 17503272) (.lf 18730344 18841150)) (.spT (.lf 17475702 17475702) (.lf 18702947 18813753)))) (.spT (.spC (.spT (.lf 12309310 12309310) (.lf 14878803 14878803)) (.spT (.lf 12284691 12284691) (.lf 14852872 14852872))) (.spC (.spT (.lf 17448296 17448296) (.lf 18679761 18787672)) (.spT (.lf 17421053 17421053) (.lf 18652398 18760309))))) (.spC (.spT (.lf 23918176 23918176) (.lf 29061143 29061143)) (.spT (.lf 23856744 23856744) (.lf 28994416 28994416)))) (.spT (.spC (.spT (.spC (.spT (.lf 12260209 12260209) (.lf 14827090 14827090)) (.spT (.lf 12235863 12235863) (.lf 14801457 14801457))) (.spC (.spT (.lf 17393972 17393972) (.lf 18625101 18738804)) (.spT (.lf 17367051 17367051) (.lf 18588742 18702444)))) (.spT (.spC (.spT (.lf 12211653 12211653) (.lf 14775971 14775971)) (.spT (.lf 12187576 12187576) (.lf 14750630 14750630))) (.spC (.spT (.lf 17340289 17340289) (.lf 18561579 18675228)) (.spT (.lf 17313684 17313684) (.lf 18534389 18648038))))) (.spC (.spT (.lf 23796082 23796082) (.lf 28928555 28928555)) (.spT (.lf 23736178 23736178) (.lf 28863547 28863547)))))) = true) :=
  ⟨c4_B0a_sub_100, c4_B0a_sub_101⟩

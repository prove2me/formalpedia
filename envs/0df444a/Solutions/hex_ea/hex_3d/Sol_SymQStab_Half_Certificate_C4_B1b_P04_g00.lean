-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:56.891672+00:00
-- url     : https://prove2.me/submissions/1bef3539-05aa-4de0-aefc-031045b7c59b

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_75_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13397156 13397156) (.lf 14105748 15298564)) (.spT (.lf 13367650 13367650) (.lf 14078278 15271094))) (.lf 20099086 20099086)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13338321 13338321) (.lf 14037020 15225638)) (.spT (.lf 13309167 13309167) (.lf 14009657 15198276))) (.lf 20031922 20031922)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25472450 25472450) (.lf 26927091 29234833)) (.spT (.lf 25398483 25398483) (.lf 26848434 29156176))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13280188 13280188) (.lf 14005994 15198972)) (.spT (.lf 13251381 13251381) (.lf 13951283 15137423))) (.lf 19965613 19965613)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13222745 13222745) (.lf 13930740 15119466)) (.spT (.lf 13194279 13194279) (.lf 13896680 15078594))) (.lf 19900143 19900143)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25325493 25325493) (.lf 26769776 29074883)) (.spT (.lf 25253464 25253464) (.lf 26691578 28996685))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13165981 13165981) (.lf 13863580 15044011)) (.spT (.lf 13137849 13137849) (.lf 13836555 15016986))) (.lf 19835496 19835496)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13109882 13109882) (.lf 13809531 14990618)) (.spT (.lf 13082080 13082080) (.lf 13782585 14963673))) (.lf 19771659 19771659)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25182378 25182378) (.lf 26626449 28929155)) (.spT (.lf 25112218 25112218) (.lf 26535706 28838413))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13054439 13054439) (.lf 13765363 14947306)) (.spT (.lf 13026959 13026959) (.lf 13725074 14900302))) (.lf 19708618 19708618)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12999638 12999638) (.lf 13691793 14867685)) (.spT (.lf 12972476 12972476) (.lf 13671708 14847599))) (.lf 19646358 19646358)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_75_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25042969 25042969) (.lf 26464161 28764343)) (.spT (.lf 24974614 24974614) (.lf 26399520 28699702))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_75 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13397156 13397156) (.lf 14105748 15298564)) (.spT (.lf 13367650 13367650) (.lf 14078278 15271094))) (.lf 20099086 20099086)) (.spT (.spC (.spT (.lf 13338321 13338321) (.lf 14037020 15225638)) (.spT (.lf 13309167 13309167) (.lf 14009657 15198276))) (.lf 20031922 20031922))) (.spC (.spT (.lf 25472450 25472450) (.lf 26927091 29234833)) (.spT (.lf 25398483 25398483) (.lf 26848434 29156176)))) (.spT (.spC (.spT (.spC (.spT (.lf 13280188 13280188) (.lf 14005994 15198972)) (.spT (.lf 13251381 13251381) (.lf 13951283 15137423))) (.lf 19965613 19965613)) (.spT (.spC (.spT (.lf 13222745 13222745) (.lf 13930740 15119466)) (.spT (.lf 13194279 13194279) (.lf 13896680 15078594))) (.lf 19900143 19900143))) (.spC (.spT (.lf 25325493 25325493) (.lf 26769776 29074883)) (.spT (.lf 25253464 25253464) (.lf 26691578 28996685))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13165981 13165981) (.lf 13863580 15044011)) (.spT (.lf 13137849 13137849) (.lf 13836555 15016986))) (.lf 19835496 19835496)) (.spT (.spC (.spT (.lf 13109882 13109882) (.lf 13809531 14990618)) (.spT (.lf 13082080 13082080) (.lf 13782585 14963673))) (.lf 19771659 19771659))) (.spC (.spT (.lf 25182378 25182378) (.lf 26626449 28929155)) (.spT (.lf 25112218 25112218) (.lf 26535706 28838413)))) (.spT (.spC (.spT (.spC (.spT (.lf 13054439 13054439) (.lf 13765363 14947306)) (.spT (.lf 13026959 13026959) (.lf 13725074 14900302))) (.lf 19708618 19708618)) (.spT (.spC (.spT (.lf 12999638 12999638) (.lf 13691793 14867685)) (.spT (.lf 12972476 12972476) (.lf 13671708 14847599))) (.lf 19646358 19646358))) (.spC (.spT (.lf 25042969 25042969) (.lf 26464161 28764343)) (.spT (.lf 24974614 24974614) (.lf 26399520 28699702)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩) (by decide +kernel) c4_B1b_sub_75_p0 c4_B1b_sub_75_p1) c4_B1b_sub_75_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩) (by decide +kernel) c4_B1b_sub_75_p3 c4_B1b_sub_75_p4) c4_B1b_sub_75_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩) (by decide +kernel) c4_B1b_sub_75_p6 c4_B1b_sub_75_p7) c4_B1b_sub_75_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩) (by decide +kernel) c4_B1b_sub_75_p9 c4_B1b_sub_75_p10) c4_B1b_sub_75_p11)))

private theorem c4_B1b_sub_76_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12945470 12945470) (.lf 13641474 14813133)) (.spT (.lf 12918619 12918619) (.lf 13614830 14786490))) (.lf 19584866 19584866)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12891923 12891923) (.lf 13601508 14779218)) (.spT (.lf 12865379 12865379) (.lf 13561660 14726087))) (.lf 19524129 19524129)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24907139 24907139) (.lf 26365743 28673337)) (.spT (.lf 24840527 24840527) (.lf 26288500 28596093))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12838987 12838987) (.lf 13544869 14718769)) (.spT (.lf 12812744 12812744) (.lf 13518388 14692288))) (.lf 19464134 19464134)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12786651 12786651) (.lf 13492216 14664562)) (.spT (.lf 12760705 12760705) (.lf 13465839 14638185))) (.lf 19404869 19404869)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24774764 24774764) (.lf 26237305 28546842)) (.spT (.lf 24709837 24709837) (.lf 26173311 28482848))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12734905 12734905) (.lf 13432994 14600922)) (.spT (.lf 12709251 12709251) (.lf 13413288 14581216))) (.lf 19346321 19346321)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12683740 12683740) (.lf 13390419 14558877)) (.spT (.lf 12658372 12658372) (.lf 13364342 14532800))) (.lf 19288478 19288478)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24645730 24645730) (.lf 26084017 28386115)) (.spT (.lf 24582429 24582429) (.lf 26007674 28309771))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12633145 12633145) (.lf 13325201 14489410)) (.spT (.lf 12608059 12608059) (.lf 13305720 14469929))) (.lf 19231328 19231328)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12583112 12583112) (.lf 13292688 14457652)) (.spT (.lf 12558303 12558303) (.lf 13266802 14431766))) (.lf 19174860 19174860)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_76_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24519922 24519922) (.lf 25918978 28212783)) (.spT (.lf 24458196 24458196) (.lf 25855730 28149535))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_76 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12945470 12945470) (.lf 13641474 14813133)) (.spT (.lf 12918619 12918619) (.lf 13614830 14786490))) (.lf 19584866 19584866)) (.spT (.spC (.spT (.lf 12891923 12891923) (.lf 13601508 14779218)) (.spT (.lf 12865379 12865379) (.lf 13561660 14726087))) (.lf 19524129 19524129))) (.spC (.spT (.lf 24907139 24907139) (.lf 26365743 28673337)) (.spT (.lf 24840527 24840527) (.lf 26288500 28596093)))) (.spT (.spC (.spT (.spC (.spT (.lf 12838987 12838987) (.lf 13544869 14718769)) (.spT (.lf 12812744 12812744) (.lf 13518388 14692288))) (.lf 19464134 19464134)) (.spT (.spC (.spT (.lf 12786651 12786651) (.lf 13492216 14664562)) (.spT (.lf 12760705 12760705) (.lf 13465839 14638185))) (.lf 19404869 19404869))) (.spC (.spT (.lf 24774764 24774764) (.lf 26237305 28546842)) (.spT (.lf 24709837 24709837) (.lf 26173311 28482848))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12734905 12734905) (.lf 13432994 14600922)) (.spT (.lf 12709251 12709251) (.lf 13413288 14581216))) (.lf 19346321 19346321)) (.spT (.spC (.spT (.lf 12683740 12683740) (.lf 13390419 14558877)) (.spT (.lf 12658372 12658372) (.lf 13364342 14532800))) (.lf 19288478 19288478))) (.spC (.spT (.lf 24645730 24645730) (.lf 26084017 28386115)) (.spT (.lf 24582429 24582429) (.lf 26007674 28309771)))) (.spT (.spC (.spT (.spC (.spT (.lf 12633145 12633145) (.lf 13325201 14489410)) (.spT (.lf 12608059 12608059) (.lf 13305720 14469929))) (.lf 19231328 19231328)) (.spT (.spC (.spT (.lf 12583112 12583112) (.lf 13292688 14457652)) (.spT (.lf 12558303 12558303) (.lf 13266802 14431766))) (.lf 19174860 19174860))) (.spC (.spT (.lf 24519922 24519922) (.lf 25918978 28212783)) (.spT (.lf 24458196 24458196) (.lf 25855730 28149535)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩) (by decide +kernel) c4_B1b_sub_76_p0 c4_B1b_sub_76_p1) c4_B1b_sub_76_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩) (by decide +kernel) c4_B1b_sub_76_p3 c4_B1b_sub_76_p4) c4_B1b_sub_76_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩) (by decide +kernel) c4_B1b_sub_76_p6 c4_B1b_sub_76_p7) c4_B1b_sub_76_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩) (by decide +kernel) c4_B1b_sub_76_p9 c4_B1b_sub_76_p10) c4_B1b_sub_76_p11)))

private theorem c4_B1b_sub_77_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12533631 12533631) (.lf 13223198 14383868)) (.spT (.lf 12509095 12509095) (.lf 13203846 14364517))) (.lf 19119063 19119063)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12484693 12484693) (.lf 13184495 14345809)) (.spT (.lf 12460425 12460425) (.lf 13152338 14307221))) (.lf 19063926 19063926)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24397237 24397237) (.lf 25801353 28098077)) (.spT (.lf 24337032 24337032) (.lf 25738269 28034993))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12436289 12436289) (.lf 13142233 14306614)) (.spT (.lf 12412285 12412285) (.lf 13110335 14268336))) (.lf 19009437 19009437)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12388411 12388411) (.lf 13078287 14230586)) (.spT (.lf 12364667 12364667) (.lf 13052843 14205142))) (.lf 18955587 18955587)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24277570 24277570) (.lf 25675726 27969982)) (.spT (.lf 24218839 24218839) (.lf 25600430 27894687))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12341050 12341050) (.lf 13033725 14181645)) (.spT (.lf 12317561 12317561) (.lf 13008367 14156287))) (.lf 18902366 18902366)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12294198 12294198) (.lf 12995503 14149148)) (.spT (.lf 12270960 12270960) (.lf 12970220 14123865))) (.lf 18849762 18849762)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24160826 24160826) (.lf 25563178 27862219)) (.spT (.lf 24103521 24103521) (.lf 25500768 27787327))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12247847 12247847) (.lf 12941203 14092649)) (.spT (.lf 12224856 12224856) (.lf 12916001 14067447))) (.lf 18797767 18797767)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12201988 12201988) (.lf 12897099 14048088)) (.spT (.lf 12179241 12179241) (.lf 12871983 14016693))) (.lf 18746370 18746370)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_77_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24046911 24046911) (.lf 25438602 27728182)) (.spT (.lf 23990986 23990986) (.lf 25376496 27666076))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_77 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12533631 12533631) (.lf 13223198 14383868)) (.spT (.lf 12509095 12509095) (.lf 13203846 14364517))) (.lf 19119063 19119063)) (.spT (.spC (.spT (.lf 12484693 12484693) (.lf 13184495 14345809)) (.spT (.lf 12460425 12460425) (.lf 13152338 14307221))) (.lf 19063926 19063926))) (.spC (.spT (.lf 24397237 24397237) (.lf 25801353 28098077)) (.spT (.lf 24337032 24337032) (.lf 25738269 28034993)))) (.spT (.spC (.spT (.spC (.spT (.lf 12436289 12436289) (.lf 13142233 14306614)) (.spT (.lf 12412285 12412285) (.lf 13110335 14268336))) (.lf 19009437 19009437)) (.spT (.spC (.spT (.lf 12388411 12388411) (.lf 13078287 14230586)) (.spT (.lf 12364667 12364667) (.lf 13052843 14205142))) (.lf 18955587 18955587))) (.spC (.spT (.lf 24277570 24277570) (.lf 25675726 27969982)) (.spT (.lf 24218839 24218839) (.lf 25600430 27894687))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12341050 12341050) (.lf 13033725 14181645)) (.spT (.lf 12317561 12317561) (.lf 13008367 14156287))) (.lf 18902366 18902366)) (.spT (.spC (.spT (.lf 12294198 12294198) (.lf 12995503 14149148)) (.spT (.lf 12270960 12270960) (.lf 12970220 14123865))) (.lf 18849762 18849762))) (.spC (.spT (.lf 24160826 24160826) (.lf 25563178 27862219)) (.spT (.lf 24103521 24103521) (.lf 25500768 27787327)))) (.spT (.spC (.spT (.spC (.spT (.lf 12247847 12247847) (.lf 12941203 14092649)) (.spT (.lf 12224856 12224856) (.lf 12916001 14067447))) (.lf 18797767 18797767)) (.spT (.spC (.spT (.lf 12201988 12201988) (.lf 12897099 14048088)) (.spT (.lf 12179241 12179241) (.lf 12871983 14016693))) (.lf 18746370 18746370))) (.spC (.spT (.lf 24046911 24046911) (.lf 25438602 27728182)) (.spT (.lf 23990986 23990986) (.lf 25376496 27666076)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩) (by decide +kernel) c4_B1b_sub_77_p0 c4_B1b_sub_77_p1) c4_B1b_sub_77_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩) (by decide +kernel) c4_B1b_sub_77_p3 c4_B1b_sub_77_p4) c4_B1b_sub_77_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩) (by decide +kernel) c4_B1b_sub_77_p6 c4_B1b_sub_77_p7) c4_B1b_sub_77_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩) (by decide +kernel) c4_B1b_sub_77_p9 c4_B1b_sub_77_p10) c4_B1b_sub_77_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13397156 13397156) (.lf 14105748 15298564)) (.spT (.lf 13367650 13367650) (.lf 14078278 15271094))) (.lf 20099086 20099086)) (.spT (.spC (.spT (.lf 13338321 13338321) (.lf 14037020 15225638)) (.spT (.lf 13309167 13309167) (.lf 14009657 15198276))) (.lf 20031922 20031922))) (.spC (.spT (.lf 25472450 25472450) (.lf 26927091 29234833)) (.spT (.lf 25398483 25398483) (.lf 26848434 29156176)))) (.spT (.spC (.spT (.spC (.spT (.lf 13280188 13280188) (.lf 14005994 15198972)) (.spT (.lf 13251381 13251381) (.lf 13951283 15137423))) (.lf 19965613 19965613)) (.spT (.spC (.spT (.lf 13222745 13222745) (.lf 13930740 15119466)) (.spT (.lf 13194279 13194279) (.lf 13896680 15078594))) (.lf 19900143 19900143))) (.spC (.spT (.lf 25325493 25325493) (.lf 26769776 29074883)) (.spT (.lf 25253464 25253464) (.lf 26691578 28996685))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13165981 13165981) (.lf 13863580 15044011)) (.spT (.lf 13137849 13137849) (.lf 13836555 15016986))) (.lf 19835496 19835496)) (.spT (.spC (.spT (.lf 13109882 13109882) (.lf 13809531 14990618)) (.spT (.lf 13082080 13082080) (.lf 13782585 14963673))) (.lf 19771659 19771659))) (.spC (.spT (.lf 25182378 25182378) (.lf 26626449 28929155)) (.spT (.lf 25112218 25112218) (.lf 26535706 28838413)))) (.spT (.spC (.spT (.spC (.spT (.lf 13054439 13054439) (.lf 13765363 14947306)) (.spT (.lf 13026959 13026959) (.lf 13725074 14900302))) (.lf 19708618 19708618)) (.spT (.spC (.spT (.lf 12999638 12999638) (.lf 13691793 14867685)) (.spT (.lf 12972476 12972476) (.lf 13671708 14847599))) (.lf 19646358 19646358))) (.spC (.spT (.lf 25042969 25042969) (.lf 26464161 28764343)) (.spT (.lf 24974614 24974614) (.lf 26399520 28699702)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12945470 12945470) (.lf 13641474 14813133)) (.spT (.lf 12918619 12918619) (.lf 13614830 14786490))) (.lf 19584866 19584866)) (.spT (.spC (.spT (.lf 12891923 12891923) (.lf 13601508 14779218)) (.spT (.lf 12865379 12865379) (.lf 13561660 14726087))) (.lf 19524129 19524129))) (.spC (.spT (.lf 24907139 24907139) (.lf 26365743 28673337)) (.spT (.lf 24840527 24840527) (.lf 26288500 28596093)))) (.spT (.spC (.spT (.spC (.spT (.lf 12838987 12838987) (.lf 13544869 14718769)) (.spT (.lf 12812744 12812744) (.lf 13518388 14692288))) (.lf 19464134 19464134)) (.spT (.spC (.spT (.lf 12786651 12786651) (.lf 13492216 14664562)) (.spT (.lf 12760705 12760705) (.lf 13465839 14638185))) (.lf 19404869 19404869))) (.spC (.spT (.lf 24774764 24774764) (.lf 26237305 28546842)) (.spT (.lf 24709837 24709837) (.lf 26173311 28482848))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12734905 12734905) (.lf 13432994 14600922)) (.spT (.lf 12709251 12709251) (.lf 13413288 14581216))) (.lf 19346321 19346321)) (.spT (.spC (.spT (.lf 12683740 12683740) (.lf 13390419 14558877)) (.spT (.lf 12658372 12658372) (.lf 13364342 14532800))) (.lf 19288478 19288478))) (.spC (.spT (.lf 24645730 24645730) (.lf 26084017 28386115)) (.spT (.lf 24582429 24582429) (.lf 26007674 28309771)))) (.spT (.spC (.spT (.spC (.spT (.lf 12633145 12633145) (.lf 13325201 14489410)) (.spT (.lf 12608059 12608059) (.lf 13305720 14469929))) (.lf 19231328 19231328)) (.spT (.spC (.spT (.lf 12583112 12583112) (.lf 13292688 14457652)) (.spT (.lf 12558303 12558303) (.lf 13266802 14431766))) (.lf 19174860 19174860))) (.spC (.spT (.lf 24519922 24519922) (.lf 25918978 28212783)) (.spT (.lf 24458196 24458196) (.lf 25855730 28149535)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12533631 12533631) (.lf 13223198 14383868)) (.spT (.lf 12509095 12509095) (.lf 13203846 14364517))) (.lf 19119063 19119063)) (.spT (.spC (.spT (.lf 12484693 12484693) (.lf 13184495 14345809)) (.spT (.lf 12460425 12460425) (.lf 13152338 14307221))) (.lf 19063926 19063926))) (.spC (.spT (.lf 24397237 24397237) (.lf 25801353 28098077)) (.spT (.lf 24337032 24337032) (.lf 25738269 28034993)))) (.spT (.spC (.spT (.spC (.spT (.lf 12436289 12436289) (.lf 13142233 14306614)) (.spT (.lf 12412285 12412285) (.lf 13110335 14268336))) (.lf 19009437 19009437)) (.spT (.spC (.spT (.lf 12388411 12388411) (.lf 13078287 14230586)) (.spT (.lf 12364667 12364667) (.lf 13052843 14205142))) (.lf 18955587 18955587))) (.spC (.spT (.lf 24277570 24277570) (.lf 25675726 27969982)) (.spT (.lf 24218839 24218839) (.lf 25600430 27894687))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12341050 12341050) (.lf 13033725 14181645)) (.spT (.lf 12317561 12317561) (.lf 13008367 14156287))) (.lf 18902366 18902366)) (.spT (.spC (.spT (.lf 12294198 12294198) (.lf 12995503 14149148)) (.spT (.lf 12270960 12270960) (.lf 12970220 14123865))) (.lf 18849762 18849762))) (.spC (.spT (.lf 24160826 24160826) (.lf 25563178 27862219)) (.spT (.lf 24103521 24103521) (.lf 25500768 27787327)))) (.spT (.spC (.spT (.spC (.spT (.lf 12247847 12247847) (.lf 12941203 14092649)) (.spT (.lf 12224856 12224856) (.lf 12916001 14067447))) (.lf 18797767 18797767)) (.spT (.spC (.spT (.lf 12201988 12201988) (.lf 12897099 14048088)) (.spT (.lf 12179241 12179241) (.lf 12871983 14016693))) (.lf 18746370 18746370))) (.spC (.spT (.lf 24046911 24046911) (.lf 25438602 27728182)) (.spT (.lf 23990986 23990986) (.lf 25376496 27666076)))))) = true) :=
  ⟨c4_B1b_sub_75, c4_B1b_sub_76, c4_B1b_sub_77⟩

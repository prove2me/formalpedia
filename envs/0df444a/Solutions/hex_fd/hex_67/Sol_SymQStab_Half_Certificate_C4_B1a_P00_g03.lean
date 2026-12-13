-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:25:38.573599+00:00
-- url     : https://prove2.me/submissions/acf5a1ef-4125-4c01-8b13-6b0a87c67270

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_10_p0 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 166437703 190643944) (.lf 166437703 190643944)) (.spC (.lf 226263237 263891873) (.lf 226263237 263891873))) (.spT (.lf 176894553 176894553) (.lf 195585717 225737841))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_10_p1 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 176292770 176292770) (.lf 195299773 224975417)) (.spT (.lf 175985161 175985161) (.lf 195299773 224498844))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_10_p2 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 175888517 175888517) (.lf 195489471 224403249)) (.spT (.lf 175946632 175946632) (.lf 195775972 224403249))) (.spC (.spT (.lf 176120347 176120347) (.lf 196158722 224594624)) (.spT (.lf 176381666 176381666) (.lf 196638093 224882247)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_10 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 166437703 190643944) (.lf 166437703 190643944)) (.spC (.lf 226263237 263891873) (.lf 226263237 263891873))) (.spT (.lf 176894553 176894553) (.lf 195585717 225737841))) (.spC (.spT (.lf 176292770 176292770) (.lf 195299773 224975417)) (.spT (.lf 175985161 175985161) (.lf 195299773 224498844)))) (.spC (.spC (.spT (.lf 175888517 175888517) (.lf 195489471 224403249)) (.spT (.lf 175946632 175946632) (.lf 195775972 224403249))) (.spC (.spT (.lf 176120347 176120347) (.lf 196158722 224594624)) (.spT (.lf 176381666 176381666) (.lf 196638093 224882247))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B1a_sub_10_p0 c4_B1a_sub_10_p1) c4_B1a_sub_10_p2)

private theorem c4_B1a_sub_11_p0 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 312909127 376447367) (.lf 312909127 376447367)) (.spC (.lf 427352742 531453277) (.lf 427352742 531453277))) (.spT (.spC (.lf 313673812 375172184) (.lf 313673812 375172184)) (.lf 371761554 452138443))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_11_p1 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 315356119 375295708) (.lf 315356119 375295708)) (.lf 373755400 452674756)) (.spT (.lf 317674914 376558879) (.lf 376503601 454506890))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_11 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 312909127 376447367) (.lf 312909127 376447367)) (.spC (.lf 427352742 531453277) (.lf 427352742 531453277))) (.spT (.spC (.lf 313673812 375172184) (.lf 313673812 375172184)) (.lf 371761554 452138443))) (.spC (.spT (.spC (.lf 315356119 375295708) (.lf 315356119 375295708)) (.lf 373755400 452674756)) (.spT (.lf 317674914 376558879) (.lf 376503601 454506890)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B1a_sub_11_p0 c4_B1a_sub_11_p1)

theorem c4_B1a_sub_12 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 593273659 778612845) (.lf 593273659 778612845)) (.lf 699898878 953587565)) (.spT (.spC (.lf 602903777 783715019) (.lf 602903777 783715019)) (.lf 711259756 958751600))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_13 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1105527759 1738374146) (.lf 1105527759 1738374146)) (.lf 1298234432 2184642232)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1a_sub_15_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16298204 16298204) (.lf 17647872 19169416)) (.spT (.lf 16247466 16247466) (.lf 17596270 19109214))) (.spT (.lf 16172107 16172107) (.lf 17527551 19031912))) (.lf 21605033 23489169)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16073003 16073003) (.lf 17443087 18921742)) (.spT (.lf 15975433 15975433) (.lf 17341080 18836736))) (.lf 21426566 23289706)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15879364 15879364) (.lf 17249250 18728003)) (.spT (.lf 15784761 15784761) (.lf 17165353 18635716))) (.lf 21249401 23102124)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15691589 15691589) (.lf 17082039 18541182)) (.spT (.lf 15599818 15599818) (.lf 16990913 18441771))) (.lf 21084036 22905753)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15509414 15509414) (.lf 16907970 18349341)) (.spT (.lf 15420348 15420348) (.lf 16825772 18250704))) (.lf 26064098 26064098)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15332590 15332590) (.lf 16735611 18176218)) (.spT (.lf 15246111 15246111) (.lf 16654054 18078349))) (.lf 25900827 25900827)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15160884 15160884) (.lf 16581156 17981847)) (.spT (.lf 15076880 15076880) (.lf 16484001 17884692))) (.lf 25742604 25742604)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14994075 14994075) (.lf 16412273 17811460)) (.spT (.lf 14912442 14912442) (.lf 16348288 17723480))) (.lf 25589212 25589212)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p8 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14831956 14831956) (.lf 16279843 17645924)) (.spT (.lf 14752594 14752594) (.lf 16200429 17558569))) (.lf 25440442 25440442)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p9 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14674331 14674331) (.lf 16129497 17478222)) (.spT (.lf 14597146 14597146) (.lf 16050817 17399541))) (.lf 25296101 25296101)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p10 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14521015 14521015) (.lf 15980442 17321744)) (.spT (.lf 14445918 14445918) (.lf 15918080 17243790))) (.lf 25156003 25156003)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p11 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14371833 14371833) (.lf 15840604 17164557)) (.spT (.lf 14298740 14298740) (.lf 15778666 17087135))) (.lf 25019975 25019975)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p12 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14226619 14226619) (.lf 15707741 17015547)) (.spT (.lf 14155450 14155450) (.lf 15646800 16939370))) (.lf 24887852 24887852)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p13 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14085215 14085215) (.lf 15593186 16878472)) (.spT (.lf 14015896 14015896) (.lf 15517491 16802777))) (.lf 24759477 24759477)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p14 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13947475 13947475) (.lf 15449507 16727508)) (.spT (.lf 13879933 13879933) (.lf 15374291 16652292))) (.lf 24634702 24634702)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_15_p15 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13813256 13813256) (.lf 15329336 16590462)) (.spT (.lf 13747424 13747424) (.lf 15262037 16523163))) (.lf 24513389 24513389)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_15 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16298204 16298204) (.lf 17647872 19169416)) (.spT (.lf 16247466 16247466) (.lf 17596270 19109214))) (.spT (.lf 16172107 16172107) (.lf 17527551 19031912))) (.lf 21605033 23489169)) (.spT (.spC (.spT (.lf 16073003 16073003) (.lf 17443087 18921742)) (.spT (.lf 15975433 15975433) (.lf 17341080 18836736))) (.lf 21426566 23289706))) (.spC (.spT (.spC (.spT (.lf 15879364 15879364) (.lf 17249250 18728003)) (.spT (.lf 15784761 15784761) (.lf 17165353 18635716))) (.lf 21249401 23102124)) (.spT (.spC (.spT (.lf 15691589 15691589) (.lf 17082039 18541182)) (.spT (.lf 15599818 15599818) (.lf 16990913 18441771))) (.lf 21084036 22905753)))) (.spC (.spC (.spT (.spC (.spT (.lf 15509414 15509414) (.lf 16907970 18349341)) (.spT (.lf 15420348 15420348) (.lf 16825772 18250704))) (.lf 26064098 26064098)) (.spT (.spC (.spT (.lf 15332590 15332590) (.lf 16735611 18176218)) (.spT (.lf 15246111 15246111) (.lf 16654054 18078349))) (.lf 25900827 25900827))) (.spC (.spT (.spC (.spT (.lf 15160884 15160884) (.lf 16581156 17981847)) (.spT (.lf 15076880 15076880) (.lf 16484001 17884692))) (.lf 25742604 25742604)) (.spT (.spC (.spT (.lf 14994075 14994075) (.lf 16412273 17811460)) (.spT (.lf 14912442 14912442) (.lf 16348288 17723480))) (.lf 25589212 25589212))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14831956 14831956) (.lf 16279843 17645924)) (.spT (.lf 14752594 14752594) (.lf 16200429 17558569))) (.lf 25440442 25440442)) (.spT (.spC (.spT (.lf 14674331 14674331) (.lf 16129497 17478222)) (.spT (.lf 14597146 14597146) (.lf 16050817 17399541))) (.lf 25296101 25296101))) (.spC (.spT (.spC (.spT (.lf 14521015 14521015) (.lf 15980442 17321744)) (.spT (.lf 14445918 14445918) (.lf 15918080 17243790))) (.lf 25156003 25156003)) (.spT (.spC (.spT (.lf 14371833 14371833) (.lf 15840604 17164557)) (.spT (.lf 14298740 14298740) (.lf 15778666 17087135))) (.lf 25019975 25019975)))) (.spC (.spC (.spT (.spC (.spT (.lf 14226619 14226619) (.lf 15707741 17015547)) (.spT (.lf 14155450 14155450) (.lf 15646800 16939370))) (.lf 24887852 24887852)) (.spT (.spC (.spT (.lf 14085215 14085215) (.lf 15593186 16878472)) (.spT (.lf 14015896 14015896) (.lf 15517491 16802777))) (.lf 24759477 24759477))) (.spC (.spT (.spC (.spT (.lf 13947475 13947475) (.lf 15449507 16727508)) (.spT (.lf 13879933 13879933) (.lf 15374291 16652292))) (.lf 24634702 24634702)) (.spT (.spC (.spT (.lf 13813256 13813256) (.lf 15329336 16590462)) (.spT (.lf 13747424 13747424) (.lf 15262037 16523163))) (.lf 24513389 24513389)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩) (by decide +kernel) c4_B1a_sub_15_p0 c4_B1a_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩) (by decide +kernel) c4_B1a_sub_15_p2 c4_B1a_sub_15_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩) (by decide +kernel) c4_B1a_sub_15_p4 c4_B1a_sub_15_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩) (by decide +kernel) c4_B1a_sub_15_p6 c4_B1a_sub_15_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩) (by decide +kernel) c4_B1a_sub_15_p8 c4_B1a_sub_15_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩) (by decide +kernel) c4_B1a_sub_15_p10 c4_B1a_sub_15_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩) (by decide +kernel) c4_B1a_sub_15_p12 c4_B1a_sub_15_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩) (by decide +kernel) c4_B1a_sub_15_p14 c4_B1a_sub_15_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 166437703 190643944) (.lf 166437703 190643944)) (.spC (.lf 226263237 263891873) (.lf 226263237 263891873))) (.spT (.lf 176894553 176894553) (.lf 195585717 225737841))) (.spC (.spT (.lf 176292770 176292770) (.lf 195299773 224975417)) (.spT (.lf 175985161 175985161) (.lf 195299773 224498844)))) (.spC (.spC (.spT (.lf 175888517 175888517) (.lf 195489471 224403249)) (.spT (.lf 175946632 175946632) (.lf 195775972 224403249))) (.spC (.spT (.lf 176120347 176120347) (.lf 196158722 224594624)) (.spT (.lf 176381666 176381666) (.lf 196638093 224882247))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 312909127 376447367) (.lf 312909127 376447367)) (.spC (.lf 427352742 531453277) (.lf 427352742 531453277))) (.spT (.spC (.lf 313673812 375172184) (.lf 313673812 375172184)) (.lf 371761554 452138443))) (.spC (.spT (.spC (.lf 315356119 375295708) (.lf 315356119 375295708)) (.lf 373755400 452674756)) (.spT (.lf 317674914 376558879) (.lf 376503601 454506890)))) = true) ∧
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 593273659 778612845) (.lf 593273659 778612845)) (.lf 699898878 953587565)) (.spT (.spC (.lf 602903777 783715019) (.lf 602903777 783715019)) (.lf 711259756 958751600))) = true) ∧
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1105527759 1738374146) (.lf 1105527759 1738374146)) (.lf 1298234432 2184642232)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16298204 16298204) (.lf 17647872 19169416)) (.spT (.lf 16247466 16247466) (.lf 17596270 19109214))) (.spT (.lf 16172107 16172107) (.lf 17527551 19031912))) (.lf 21605033 23489169)) (.spT (.spC (.spT (.lf 16073003 16073003) (.lf 17443087 18921742)) (.spT (.lf 15975433 15975433) (.lf 17341080 18836736))) (.lf 21426566 23289706))) (.spC (.spT (.spC (.spT (.lf 15879364 15879364) (.lf 17249250 18728003)) (.spT (.lf 15784761 15784761) (.lf 17165353 18635716))) (.lf 21249401 23102124)) (.spT (.spC (.spT (.lf 15691589 15691589) (.lf 17082039 18541182)) (.spT (.lf 15599818 15599818) (.lf 16990913 18441771))) (.lf 21084036 22905753)))) (.spC (.spC (.spT (.spC (.spT (.lf 15509414 15509414) (.lf 16907970 18349341)) (.spT (.lf 15420348 15420348) (.lf 16825772 18250704))) (.lf 26064098 26064098)) (.spT (.spC (.spT (.lf 15332590 15332590) (.lf 16735611 18176218)) (.spT (.lf 15246111 15246111) (.lf 16654054 18078349))) (.lf 25900827 25900827))) (.spC (.spT (.spC (.spT (.lf 15160884 15160884) (.lf 16581156 17981847)) (.spT (.lf 15076880 15076880) (.lf 16484001 17884692))) (.lf 25742604 25742604)) (.spT (.spC (.spT (.lf 14994075 14994075) (.lf 16412273 17811460)) (.spT (.lf 14912442 14912442) (.lf 16348288 17723480))) (.lf 25589212 25589212))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14831956 14831956) (.lf 16279843 17645924)) (.spT (.lf 14752594 14752594) (.lf 16200429 17558569))) (.lf 25440442 25440442)) (.spT (.spC (.spT (.lf 14674331 14674331) (.lf 16129497 17478222)) (.spT (.lf 14597146 14597146) (.lf 16050817 17399541))) (.lf 25296101 25296101))) (.spC (.spT (.spC (.spT (.lf 14521015 14521015) (.lf 15980442 17321744)) (.spT (.lf 14445918 14445918) (.lf 15918080 17243790))) (.lf 25156003 25156003)) (.spT (.spC (.spT (.lf 14371833 14371833) (.lf 15840604 17164557)) (.spT (.lf 14298740 14298740) (.lf 15778666 17087135))) (.lf 25019975 25019975)))) (.spC (.spC (.spT (.spC (.spT (.lf 14226619 14226619) (.lf 15707741 17015547)) (.spT (.lf 14155450 14155450) (.lf 15646800 16939370))) (.lf 24887852 24887852)) (.spT (.spC (.spT (.lf 14085215 14085215) (.lf 15593186 16878472)) (.spT (.lf 14015896 14015896) (.lf 15517491 16802777))) (.lf 24759477 24759477))) (.spC (.spT (.spC (.spT (.lf 13947475 13947475) (.lf 15449507 16727508)) (.spT (.lf 13879933 13879933) (.lf 15374291 16652292))) (.lf 24634702 24634702)) (.spT (.spC (.spT (.lf 13813256 13813256) (.lf 15329336 16590462)) (.spT (.lf 13747424 13747424) (.lf 15262037 16523163))) (.lf 24513389 24513389)))))) = true) :=
  ⟨c4_B1a_sub_10, c4_B1a_sub_11, c4_B1a_sub_12, c4_B1a_sub_13, c4_B1a_bot_s0_2, c4_B1a_sub_15⟩

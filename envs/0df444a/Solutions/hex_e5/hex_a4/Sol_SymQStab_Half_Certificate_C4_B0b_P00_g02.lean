-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:28:03.618006+00:00
-- url     : https://prove2.me/submissions/5a19883c-6c08-4357-9d5e-ae03eb7d06fb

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_9_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 33685845 34573757) (.lf 33685845 34573757)) (.lf 37657539 38692551)) (.lf 37584132 38582441)) (.lf 37365195 38363504)) (.spC (.lf 36643860 37606102) (.lf 36924123 36924123))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_9_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35969805 36933293) (.spC (.lf 35829298 36757659) (.lf 35829298 36757659))) (.spC (.spC (.lf 35551004 36479553) (.lf 35551004 36479553)) (.spC (.lf 35274343 36185600) (.lf 35274343 36185600)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_9_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35026852 35939233) (.lf 35026852 35939233)) (.spC (.lf 34805271 35683562) (.lf 35180191 35180191))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_9_p3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 34567936 35463040) (.spT (.lf 30884867 30884867) (.lf 34534178 35395525))) (.spC (.spT (.lf 30776268 30776268) (.lf 34416322 35294547)) (.spT (.lf 30670604 30670604) (.lf 34332421 35193866)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_9_p4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30567769 30567769) (.lf 34216062 35077899)) (.spT (.lf 30467660 30467660) (.lf 34132649 34977803))) (.spC (.spT (.lf 30370181 30370181) (.lf 34032748 34878000)) (.spT (.lf 30275238 30275238) (.lf 33933238 34778489)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_9_p5 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30182744 30182744) (.lf 33834498 34696335)) (.spT (.lf 30092614 30092614) (.lf 33768479 34597307))) (.spC (.spT (.lf 30004768 30004768) (.lf 33669773 34498697)) (.spT (.lf 29919129 29919129) (.lf 33604076 34433000)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_9 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33685845 34573757) (.lf 33685845 34573757)) (.lf 37657539 38692551)) (.lf 37584132 38582441)) (.lf 37365195 38363504)) (.spC (.lf 36643860 37606102) (.lf 36924123 36924123))) (.spC (.spC (.lf 35969805 36933293) (.spC (.lf 35829298 36757659) (.lf 35829298 36757659))) (.spC (.spC (.lf 35551004 36479553) (.lf 35551004 36479553)) (.spC (.lf 35274343 36185600) (.lf 35274343 36185600))))) (.spC (.spC (.spC (.spC (.lf 35026852 35939233) (.lf 35026852 35939233)) (.spC (.lf 34805271 35683562) (.lf 35180191 35180191))) (.spC (.spC (.lf 34567936 35463040) (.spT (.lf 30884867 30884867) (.lf 34534178 35395525))) (.spC (.spT (.lf 30776268 30776268) (.lf 34416322 35294547)) (.spT (.lf 30670604 30670604) (.lf 34332421 35193866))))) (.spC (.spC (.spC (.spT (.lf 30567769 30567769) (.lf 34216062 35077899)) (.spT (.lf 30467660 30467660) (.lf 34132649 34977803))) (.spC (.spT (.lf 30370181 30370181) (.lf 34032748 34878000)) (.spT (.lf 30275238 30275238) (.lf 33933238 34778489)))) (.spC (.spC (.spT (.lf 30182744 30182744) (.lf 33834498 34696335)) (.spT (.lf 30092614 30092614) (.lf 33768479 34597307))) (.spC (.spT (.lf 30004768 30004768) (.lf 33669773 34498697)) (.spT (.lf 29919129 29919129) (.lf 33604076 34433000))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B0b_sub_9_p0 c4_B0b_sub_9_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B0b_sub_9_p2 c4_B0b_sub_9_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B0b_sub_9_p4 c4_B0b_sub_9_p5)))

private theorem c4_B0b_sub_10_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29835623 29835623) (.lf 33516953 34344711)) (.spT (.lf 29754180 29754180) (.lf 33451554 34262962))) (.spC (.spT (.lf 29674733 29674733) (.lf 33370020 34181469)) (.spT (.lf 29597217 29597217) (.lf 33304908 34116356)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_10_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29521570 29521570) (.lf 33223897 34035369)) (.spT (.lf 29447734 29447734) (.lf 33142863 33954335))) (.spC (.spT (.lf 29375651 29375651) (.lf 33078225 33889666)) (.spT (.lf 29305267 29305267) (.lf 33029795 33825091)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_10_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29236530 29236530) (.lf 32949367 33744798)) (.spT (.lf 29169390 29169390) (.lf 32885076 33680506))) (.spC (.spT (.lf 29103798 29103798) (.lf 32820909 33616340)) (.spT (.lf 29039709 29039709) (.lf 32756869 33552299)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_10_p3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28977078 28977078) (.lf 32708947 33488390)) (.spT (.lf 28915863 28915863) (.lf 32645124 33424568))) (.spC (.spT (.lf 28856021 28856021) (.lf 32597312 33376756)) (.spT (.lf 28797514 28797514) (.lf 32533708 33313151)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_10_p4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28740304 28740304) (.lf 32487688 33267176)) (.spT (.lf 28684354 28684354) (.lf 32424297 33203785))) (.spC (.spT (.lf 28629628 28629628) (.lf 32376847 33156312)) (.spT (.lf 28576093 28576093) (.lf 32329443 33093106)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_10_p5 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28523716 28523716) (.lf 32282139 33045787)) (.spT (.lf 28472465 28472465) (.lf 32234897 32998545))) (.spC (.spT (.lf 28422310 28422310) (.lf 32187693 32951333)) (.spT (.lf 28373221 28373221) (.lf 32140566 32904206)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_10_p6 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28325171 28325171) (.lf 32093527 32857122)) (.spT (.lf 28278131 28278131) (.lf 32062201 32810133))) (.spC (.spT (.lf 28232075 28232075) (.lf 32015258 32763189)) (.spT (.lf 28186977 28186977) (.lf 31968406 32716338)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_10_p7 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28142814 28142814) (.lf 31921707 32669623)) (.spT (.lf 28099560 28099560) (.lf 31890548 32638465))) (.spC (.spT (.lf 28057194 28057194) (.lf 31843872 32591758)) (.spT (.lf 28015692 28015692) (.lf 31812774 32545111)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_10 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 29835623 29835623) (.lf 33516953 34344711)) (.spT (.lf 29754180 29754180) (.lf 33451554 34262962))) (.spC (.spT (.lf 29674733 29674733) (.lf 33370020 34181469)) (.spT (.lf 29597217 29597217) (.lf 33304908 34116356)))) (.spC (.spC (.spT (.lf 29521570 29521570) (.lf 33223897 34035369)) (.spT (.lf 29447734 29447734) (.lf 33142863 33954335))) (.spC (.spT (.lf 29375651 29375651) (.lf 33078225 33889666)) (.spT (.lf 29305267 29305267) (.lf 33029795 33825091))))) (.spC (.spC (.spC (.spT (.lf 29236530 29236530) (.lf 32949367 33744798)) (.spT (.lf 29169390 29169390) (.lf 32885076 33680506))) (.spC (.spT (.lf 29103798 29103798) (.lf 32820909 33616340)) (.spT (.lf 29039709 29039709) (.lf 32756869 33552299)))) (.spC (.spC (.spT (.lf 28977078 28977078) (.lf 32708947 33488390)) (.spT (.lf 28915863 28915863) (.lf 32645124 33424568))) (.spC (.spT (.lf 28856021 28856021) (.lf 32597312 33376756)) (.spT (.lf 28797514 28797514) (.lf 32533708 33313151)))))) (.spC (.spC (.spC (.spC (.spT (.lf 28740304 28740304) (.lf 32487688 33267176)) (.spT (.lf 28684354 28684354) (.lf 32424297 33203785))) (.spC (.spT (.lf 28629628 28629628) (.lf 32376847 33156312)) (.spT (.lf 28576093 28576093) (.lf 32329443 33093106)))) (.spC (.spC (.spT (.lf 28523716 28523716) (.lf 32282139 33045787)) (.spT (.lf 28472465 28472465) (.lf 32234897 32998545))) (.spC (.spT (.lf 28422310 28422310) (.lf 32187693 32951333)) (.spT (.lf 28373221 28373221) (.lf 32140566 32904206))))) (.spC (.spC (.spC (.spT (.lf 28325171 28325171) (.lf 32093527 32857122)) (.spT (.lf 28278131 28278131) (.lf 32062201 32810133))) (.spC (.spT (.lf 28232075 28232075) (.lf 32015258 32763189)) (.spT (.lf 28186977 28186977) (.lf 31968406 32716338)))) (.spC (.spC (.spT (.lf 28142814 28142814) (.lf 31921707 32669623)) (.spT (.lf 28099560 28099560) (.lf 31890548 32638465))) (.spC (.spT (.lf 28057194 28057194) (.lf 31843872 32591758)) (.spT (.lf 28015692 28015692) (.lf 31812774 32545111))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B0b_sub_10_p0 c4_B0b_sub_10_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B0b_sub_10_p2 c4_B0b_sub_10_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B0b_sub_10_p4 c4_B0b_sub_10_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B0b_sub_10_p6 c4_B0b_sub_10_p7)))

private theorem c4_B0b_sub_11_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 53392657 55149632) (.lf 53392657 55149632)) (.spC (.lf 69194968 71789944) (.lf 69194968 71789944))) (.spT (.lf 53837946 53837946) (.lf 60905877 62992154))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_11_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 53469883 53469883) (.lf 60580402 62637244)) (.spT (.lf 53127959 53127959) (.lf 60226476 62283317))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_11_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52809807 52809807) (.lf 59933343 61930680)) (.spT (.lf 52513335 52513335) (.lf 59641554 61638891))) (.spC (.spT (.lf 52236686 52236686) (.lf 59350788 61348352)) (.spT (.lf 51978206 51978206) (.lf 59148324 61088041)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_11_p3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51736416 51736416) (.lf 58922194 60862810)) (.spT (.lf 51509993 51509993) (.lf 58692477 60633094))) (.spC (.spT (.lf 51297745 51297745) (.lf 58492453 60404383)) (.spT (.lf 51098600 51098600) (.lf 58321339 60204750)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_11_p4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50911589 50911589) (.lf 58150843 60034615)) (.spT (.lf 50735834 50735834) (.lf 57980812 59836245))) (.spC (.spT (.lf 50570538 50570538) (.lf 57811332 59694993)) (.spT (.lf 50414976 50414976) (.lf 57698529 59525789)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_11_p5 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50268487 50268487) (.lf 57547193 59375606)) (.spT (.lf 50130467 50130467) (.lf 57434905 59235247))) (.spC (.spT (.lf 50000363 50000363) (.lf 57322837 59123233)) (.spT (.lf 49877669 49877669) (.lf 57210988 59011384)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_11_p6 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49761919 49761919) (.lf 57099477 58899833)) (.spT (.lf 49652685 49652685) (.lf 57015876 58788365))) (.spC (.spT (.lf 49549571 49549571) (.lf 56904694 58677182)) (.spT (.lf 49452213 49452213) (.lf 56849150 58593866)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_11_p7 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49360274 49360274) (.lf 56767060 58511937)) (.spT (.lf 49273442 49273442) (.lf 56683986 58428863))) (.spC (.spT (.lf 49191427 49191427) (.lf 56601020 58345898)) (.spT (.lf 49113962 49113962) (.lf 56545746 58262986)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_11_p8 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49040796 49040796) (.lf 56490404 58207644)) (.spT (.lf 48971697 48971697) (.lf 56435264 58152504))) (.spC (.spT (.lf 48906448 48906448) (.lf 56380232 58097459)) (.spT (.lf 48844848 48844848) (.lf 56325200 58014911)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_11 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 53392657 55149632) (.lf 53392657 55149632)) (.spC (.lf 69194968 71789944) (.lf 69194968 71789944))) (.spT (.lf 53837946 53837946) (.lf 60905877 62992154))) (.spC (.spT (.lf 53469883 53469883) (.lf 60580402 62637244)) (.spT (.lf 53127959 53127959) (.lf 60226476 62283317)))) (.spC (.spC (.spT (.lf 52809807 52809807) (.lf 59933343 61930680)) (.spT (.lf 52513335 52513335) (.lf 59641554 61638891))) (.spC (.spT (.lf 52236686 52236686) (.lf 59350788 61348352)) (.spT (.lf 51978206 51978206) (.lf 59148324 61088041))))) (.spC (.spC (.spC (.spT (.lf 51736416 51736416) (.lf 58922194 60862810)) (.spT (.lf 51509993 51509993) (.lf 58692477 60633094))) (.spC (.spT (.lf 51297745 51297745) (.lf 58492453 60404383)) (.spT (.lf 51098600 51098600) (.lf 58321339 60204750)))) (.spC (.spC (.spT (.lf 50911589 50911589) (.lf 58150843 60034615)) (.spT (.lf 50735834 50735834) (.lf 57980812 59836245))) (.spC (.spT (.lf 50570538 50570538) (.lf 57811332 59694993)) (.spT (.lf 50414976 50414976) (.lf 57698529 59525789)))))) (.spC (.spC (.spC (.spC (.spT (.lf 50268487 50268487) (.lf 57547193 59375606)) (.spT (.lf 50130467 50130467) (.lf 57434905 59235247))) (.spC (.spT (.lf 50000363 50000363) (.lf 57322837 59123233)) (.spT (.lf 49877669 49877669) (.lf 57210988 59011384)))) (.spC (.spC (.spT (.lf 49761919 49761919) (.lf 57099477 58899833)) (.spT (.lf 49652685 49652685) (.lf 57015876 58788365))) (.spC (.spT (.lf 49549571 49549571) (.lf 56904694 58677182)) (.spT (.lf 49452213 49452213) (.lf 56849150 58593866))))) (.spC (.spC (.spC (.spT (.lf 49360274 49360274) (.lf 56767060 58511937)) (.spT (.lf 49273442 49273442) (.lf 56683986 58428863))) (.spC (.spT (.lf 49191427 49191427) (.lf 56601020 58345898)) (.spT (.lf 49113962 49113962) (.lf 56545746 58262986)))) (.spC (.spC (.spT (.lf 49040796 49040796) (.lf 56490404 58207644)) (.spT (.lf 48971697 48971697) (.lf 56435264 58152504))) (.spC (.spT (.lf 48906448 48906448) (.lf 56380232 58097459)) (.spT (.lf 48844848 48844848) (.lf 56325200 58014911))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B0b_sub_11_p0 c4_B0b_sub_11_p1) c4_B0b_sub_11_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B0b_sub_11_p3 c4_B0b_sub_11_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B0b_sub_11_p5 c4_B0b_sub_11_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B0b_sub_11_p7 c4_B0b_sub_11_p8)))

private theorem c4_B0b_sub_12_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 92455096 96542377) (.lf 92455096 96542377)) (.spC (.lf 123695631 130315928) (.lf 123695631 130315928))) (.spT (.lf 93795120 93795120) (.lf 107443959 112692514))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_12_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 93203653 93203653) (.lf 106921876 112065810)) (.spT (.lf 92705245 92705245) (.lf 106505026 111544748))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_12_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92284572 92284572) (.lf 106091805 111132132)) (.spT (.lf 91929405 91929405) (.lf 105781595 110770220))) (.spC (.spT (.lf 91629874 91629874) (.lf 105575192 110460615)) (.spT (.lf 91377927 91377927) (.lf 105369191 110254615)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_12_p3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 91166939 91166939) (.lf 105220986 110056033)) (.spT (.lf 90991408 90991408) (.lf 105067004 109850723))) (.spC (.spT (.lf 90846733 90846733) (.lf 104964500 109748194)) (.spT (.lf 90729037 90729037) (.lf 104913248 109645690)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_12_p4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 90635034 90635034) (.lf 104862170 109543485)) (.spT (.lf 90561921 90561921) (.lf 104862170 109543485))) (.spC (.spT (.lf 90507293 90507293) (.lf 104862170 109492283)) (.spT (.lf 90469078 90469078) (.lf 104862170 109492283)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_12 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 92455096 96542377) (.lf 92455096 96542377)) (.spC (.lf 123695631 130315928) (.lf 123695631 130315928))) (.spT (.lf 93795120 93795120) (.lf 107443959 112692514))) (.spC (.spT (.lf 93203653 93203653) (.lf 106921876 112065810)) (.spT (.lf 92705245 92705245) (.lf 106505026 111544748)))) (.spC (.spC (.spT (.lf 92284572 92284572) (.lf 106091805 111132132)) (.spT (.lf 91929405 91929405) (.lf 105781595 110770220))) (.spC (.spT (.lf 91629874 91629874) (.lf 105575192 110460615)) (.spT (.lf 91377927 91377927) (.lf 105369191 110254615))))) (.spC (.spC (.spC (.spT (.lf 91166939 91166939) (.lf 105220986 110056033)) (.spT (.lf 90991408 90991408) (.lf 105067004 109850723))) (.spC (.spT (.lf 90846733 90846733) (.lf 104964500 109748194)) (.spT (.lf 90729037 90729037) (.lf 104913248 109645690)))) (.spC (.spC (.spT (.lf 90635034 90635034) (.lf 104862170 109543485)) (.spT (.lf 90561921 90561921) (.lf 104862170 109543485))) (.spC (.spT (.lf 90507293 90507293) (.lf 104862170 109492283)) (.spT (.lf 90469078 90469078) (.lf 104862170 109492283)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B0b_sub_12_p0 c4_B0b_sub_12_p1) c4_B0b_sub_12_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B0b_sub_12_p3 c4_B0b_sub_12_p4))

private theorem c4_B0b_sub_13_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 170221415 181485271) (.lf 170221415 181485271)) (.spC (.lf 230345492 250979334) (.lf 230345492 250979334))) (.spT (.spC (.lf 168945142 180416763) (.lf 168945142 180416763)) (.lf 199308555 214672921))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_13_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 168533883 179142241) (.lf 198823383 214091664)) (.spT (.lf 173191336 173191336) (.lf 198726349 213800561))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_13_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 173096227 173096227) (.lf 198822341 213703337)) (.spT (.lf 173153419 173153419) (.lf 199113727 213800465))) (.spC (.spT (.lf 173324376 173324376) (.lf 199405779 214092469)) (.spT (.lf 173581547 173581547) (.lf 199795624 214384853)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_13 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 170221415 181485271) (.lf 170221415 181485271)) (.spC (.lf 230345492 250979334) (.lf 230345492 250979334))) (.spT (.spC (.lf 168945142 180416763) (.lf 168945142 180416763)) (.lf 199308555 214672921))) (.spC (.spT (.lf 168533883 179142241) (.lf 198823383 214091664)) (.spT (.lf 173191336 173191336) (.lf 198726349 213800561)))) (.spC (.spC (.spT (.lf 173096227 173096227) (.lf 198822341 213703337)) (.spT (.lf 173153419 173153419) (.lf 199113727 213800465))) (.spC (.spT (.lf 173324376 173324376) (.lf 199405779 214092469)) (.spT (.lf 173581547 173581547) (.lf 199795624 214384853))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B0b_sub_13_p0 c4_B0b_sub_13_p1) c4_B0b_sub_13_p2)

private theorem c4_B0b_sub_14_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 318167821 356938046) (.lf 318167821 356938046)) (.spC (.lf 434534756 505710963) (.lf 434534756 505710963))) (.spT (.spC (.lf 318945357 356205147) (.lf 318945357 356205147)) (.lf 378009312 430035090))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_14_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 320658986 356913580) (.lf 320658986 356913580)) (.lf 380040280 431140197)) (.spT (.spC (.lf 322700400 358488260) (.lf 322700400 358488260)) (.lf 382459733 433187427))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_14 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 318167821 356938046) (.lf 318167821 356938046)) (.spC (.lf 434534756 505710963) (.lf 434534756 505710963))) (.spT (.spC (.lf 318945357 356205147) (.lf 318945357 356205147)) (.lf 378009312 430035090))) (.spC (.spT (.spC (.lf 320658986 356913580) (.lf 320658986 356913580)) (.lf 380040280 431140197)) (.spT (.spC (.lf 322700400 358488260) (.lf 322700400 358488260)) (.lf 382459733 433187427)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B0b_sub_14_p0 c4_B0b_sub_14_p1)

theorem c4_B0b_sub_15 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 602447952 739610248) (.lf 602447952 739610248)) (.lf 710722008 906185718)) (.spT (.spC (.lf 611333615 746260163) (.lf 611333615 746260163)) (.lf 828258447 1087142041))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33685845 34573757) (.lf 33685845 34573757)) (.lf 37657539 38692551)) (.lf 37584132 38582441)) (.lf 37365195 38363504)) (.spC (.lf 36643860 37606102) (.lf 36924123 36924123))) (.spC (.spC (.lf 35969805 36933293) (.spC (.lf 35829298 36757659) (.lf 35829298 36757659))) (.spC (.spC (.lf 35551004 36479553) (.lf 35551004 36479553)) (.spC (.lf 35274343 36185600) (.lf 35274343 36185600))))) (.spC (.spC (.spC (.spC (.lf 35026852 35939233) (.lf 35026852 35939233)) (.spC (.lf 34805271 35683562) (.lf 35180191 35180191))) (.spC (.spC (.lf 34567936 35463040) (.spT (.lf 30884867 30884867) (.lf 34534178 35395525))) (.spC (.spT (.lf 30776268 30776268) (.lf 34416322 35294547)) (.spT (.lf 30670604 30670604) (.lf 34332421 35193866))))) (.spC (.spC (.spC (.spT (.lf 30567769 30567769) (.lf 34216062 35077899)) (.spT (.lf 30467660 30467660) (.lf 34132649 34977803))) (.spC (.spT (.lf 30370181 30370181) (.lf 34032748 34878000)) (.spT (.lf 30275238 30275238) (.lf 33933238 34778489)))) (.spC (.spC (.spT (.lf 30182744 30182744) (.lf 33834498 34696335)) (.spT (.lf 30092614 30092614) (.lf 33768479 34597307))) (.spC (.spT (.lf 30004768 30004768) (.lf 33669773 34498697)) (.spT (.lf 29919129 29919129) (.lf 33604076 34433000))))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 29835623 29835623) (.lf 33516953 34344711)) (.spT (.lf 29754180 29754180) (.lf 33451554 34262962))) (.spC (.spT (.lf 29674733 29674733) (.lf 33370020 34181469)) (.spT (.lf 29597217 29597217) (.lf 33304908 34116356)))) (.spC (.spC (.spT (.lf 29521570 29521570) (.lf 33223897 34035369)) (.spT (.lf 29447734 29447734) (.lf 33142863 33954335))) (.spC (.spT (.lf 29375651 29375651) (.lf 33078225 33889666)) (.spT (.lf 29305267 29305267) (.lf 33029795 33825091))))) (.spC (.spC (.spC (.spT (.lf 29236530 29236530) (.lf 32949367 33744798)) (.spT (.lf 29169390 29169390) (.lf 32885076 33680506))) (.spC (.spT (.lf 29103798 29103798) (.lf 32820909 33616340)) (.spT (.lf 29039709 29039709) (.lf 32756869 33552299)))) (.spC (.spC (.spT (.lf 28977078 28977078) (.lf 32708947 33488390)) (.spT (.lf 28915863 28915863) (.lf 32645124 33424568))) (.spC (.spT (.lf 28856021 28856021) (.lf 32597312 33376756)) (.spT (.lf 28797514 28797514) (.lf 32533708 33313151)))))) (.spC (.spC (.spC (.spC (.spT (.lf 28740304 28740304) (.lf 32487688 33267176)) (.spT (.lf 28684354 28684354) (.lf 32424297 33203785))) (.spC (.spT (.lf 28629628 28629628) (.lf 32376847 33156312)) (.spT (.lf 28576093 28576093) (.lf 32329443 33093106)))) (.spC (.spC (.spT (.lf 28523716 28523716) (.lf 32282139 33045787)) (.spT (.lf 28472465 28472465) (.lf 32234897 32998545))) (.spC (.spT (.lf 28422310 28422310) (.lf 32187693 32951333)) (.spT (.lf 28373221 28373221) (.lf 32140566 32904206))))) (.spC (.spC (.spC (.spT (.lf 28325171 28325171) (.lf 32093527 32857122)) (.spT (.lf 28278131 28278131) (.lf 32062201 32810133))) (.spC (.spT (.lf 28232075 28232075) (.lf 32015258 32763189)) (.spT (.lf 28186977 28186977) (.lf 31968406 32716338)))) (.spC (.spC (.spT (.lf 28142814 28142814) (.lf 31921707 32669623)) (.spT (.lf 28099560 28099560) (.lf 31890548 32638465))) (.spC (.spT (.lf 28057194 28057194) (.lf 31843872 32591758)) (.spT (.lf 28015692 28015692) (.lf 31812774 32545111))))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 53392657 55149632) (.lf 53392657 55149632)) (.spC (.lf 69194968 71789944) (.lf 69194968 71789944))) (.spT (.lf 53837946 53837946) (.lf 60905877 62992154))) (.spC (.spT (.lf 53469883 53469883) (.lf 60580402 62637244)) (.spT (.lf 53127959 53127959) (.lf 60226476 62283317)))) (.spC (.spC (.spT (.lf 52809807 52809807) (.lf 59933343 61930680)) (.spT (.lf 52513335 52513335) (.lf 59641554 61638891))) (.spC (.spT (.lf 52236686 52236686) (.lf 59350788 61348352)) (.spT (.lf 51978206 51978206) (.lf 59148324 61088041))))) (.spC (.spC (.spC (.spT (.lf 51736416 51736416) (.lf 58922194 60862810)) (.spT (.lf 51509993 51509993) (.lf 58692477 60633094))) (.spC (.spT (.lf 51297745 51297745) (.lf 58492453 60404383)) (.spT (.lf 51098600 51098600) (.lf 58321339 60204750)))) (.spC (.spC (.spT (.lf 50911589 50911589) (.lf 58150843 60034615)) (.spT (.lf 50735834 50735834) (.lf 57980812 59836245))) (.spC (.spT (.lf 50570538 50570538) (.lf 57811332 59694993)) (.spT (.lf 50414976 50414976) (.lf 57698529 59525789)))))) (.spC (.spC (.spC (.spC (.spT (.lf 50268487 50268487) (.lf 57547193 59375606)) (.spT (.lf 50130467 50130467) (.lf 57434905 59235247))) (.spC (.spT (.lf 50000363 50000363) (.lf 57322837 59123233)) (.spT (.lf 49877669 49877669) (.lf 57210988 59011384)))) (.spC (.spC (.spT (.lf 49761919 49761919) (.lf 57099477 58899833)) (.spT (.lf 49652685 49652685) (.lf 57015876 58788365))) (.spC (.spT (.lf 49549571 49549571) (.lf 56904694 58677182)) (.spT (.lf 49452213 49452213) (.lf 56849150 58593866))))) (.spC (.spC (.spC (.spT (.lf 49360274 49360274) (.lf 56767060 58511937)) (.spT (.lf 49273442 49273442) (.lf 56683986 58428863))) (.spC (.spT (.lf 49191427 49191427) (.lf 56601020 58345898)) (.spT (.lf 49113962 49113962) (.lf 56545746 58262986)))) (.spC (.spC (.spT (.lf 49040796 49040796) (.lf 56490404 58207644)) (.spT (.lf 48971697 48971697) (.lf 56435264 58152504))) (.spC (.spT (.lf 48906448 48906448) (.lf 56380232 58097459)) (.spT (.lf 48844848 48844848) (.lf 56325200 58014911))))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 92455096 96542377) (.lf 92455096 96542377)) (.spC (.lf 123695631 130315928) (.lf 123695631 130315928))) (.spT (.lf 93795120 93795120) (.lf 107443959 112692514))) (.spC (.spT (.lf 93203653 93203653) (.lf 106921876 112065810)) (.spT (.lf 92705245 92705245) (.lf 106505026 111544748)))) (.spC (.spC (.spT (.lf 92284572 92284572) (.lf 106091805 111132132)) (.spT (.lf 91929405 91929405) (.lf 105781595 110770220))) (.spC (.spT (.lf 91629874 91629874) (.lf 105575192 110460615)) (.spT (.lf 91377927 91377927) (.lf 105369191 110254615))))) (.spC (.spC (.spC (.spT (.lf 91166939 91166939) (.lf 105220986 110056033)) (.spT (.lf 90991408 90991408) (.lf 105067004 109850723))) (.spC (.spT (.lf 90846733 90846733) (.lf 104964500 109748194)) (.spT (.lf 90729037 90729037) (.lf 104913248 109645690)))) (.spC (.spC (.spT (.lf 90635034 90635034) (.lf 104862170 109543485)) (.spT (.lf 90561921 90561921) (.lf 104862170 109543485))) (.spC (.spT (.lf 90507293 90507293) (.lf 104862170 109492283)) (.spT (.lf 90469078 90469078) (.lf 104862170 109492283)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 170221415 181485271) (.lf 170221415 181485271)) (.spC (.lf 230345492 250979334) (.lf 230345492 250979334))) (.spT (.spC (.lf 168945142 180416763) (.lf 168945142 180416763)) (.lf 199308555 214672921))) (.spC (.spT (.lf 168533883 179142241) (.lf 198823383 214091664)) (.spT (.lf 173191336 173191336) (.lf 198726349 213800561)))) (.spC (.spC (.spT (.lf 173096227 173096227) (.lf 198822341 213703337)) (.spT (.lf 173153419 173153419) (.lf 199113727 213800465))) (.spC (.spT (.lf 173324376 173324376) (.lf 199405779 214092469)) (.spT (.lf 173581547 173581547) (.lf 199795624 214384853))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 318167821 356938046) (.lf 318167821 356938046)) (.spC (.lf 434534756 505710963) (.lf 434534756 505710963))) (.spT (.spC (.lf 318945357 356205147) (.lf 318945357 356205147)) (.lf 378009312 430035090))) (.spC (.spT (.spC (.lf 320658986 356913580) (.lf 320658986 356913580)) (.lf 380040280 431140197)) (.spT (.spC (.lf 322700400 358488260) (.lf 322700400 358488260)) (.lf 382459733 433187427)))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 602447952 739610248) (.lf 602447952 739610248)) (.lf 710722008 906185718)) (.spT (.spC (.lf 611333615 746260163) (.lf 611333615 746260163)) (.lf 828258447 1087142041))) = true) :=
  ⟨c4_B0b_sub_9, c4_B0b_sub_10, c4_B0b_sub_11, c4_B0b_sub_12, c4_B0b_sub_13, c4_B0b_sub_14, c4_B0b_sub_15⟩

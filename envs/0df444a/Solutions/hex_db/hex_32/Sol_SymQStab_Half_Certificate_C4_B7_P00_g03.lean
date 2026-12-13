-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:15.372056+00:00
-- url     : https://prove2.me/submissions/5b0d5aa8-5b9b-4e7d-a074-228cb7d233b7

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_17_p0 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 30753552 56621048) (.lf 30753552 56621048)) (.lf 30365400 55576024)) (.spC (.lf 29867482 54257391) (.lf 29867482 54257391))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_17_p1 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 29349479 52819846) (.lf 29349479 52819846)) (.spC (.lf 28894448 51625390) (.lf 28894448 51625390))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_17_p2 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 28652172 50695988) (.lf 28652172 50695988)) (.spC (.lf 28429415 49944182) (.lf 28429415 49944182))) (.spC (.spC (.lf 28236124 49280614) (.lf 28236124 49280614)) (.spC (.lf 28125827 48756701) (.lf 28125827 48756701)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_17 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 30753552 56621048) (.lf 30753552 56621048)) (.lf 30365400 55576024)) (.spC (.lf 29867482 54257391) (.lf 29867482 54257391))) (.spC (.spC (.lf 29349479 52819846) (.lf 29349479 52819846)) (.spC (.lf 28894448 51625390) (.lf 28894448 51625390)))) (.spC (.spC (.spC (.lf 28652172 50695988) (.lf 28652172 50695988)) (.spC (.lf 28429415 49944182) (.lf 28429415 49944182))) (.spC (.spC (.lf 28236124 49280614) (.lf 28236124 49280614)) (.spC (.lf 28125827 48756701) (.lf 28125827 48756701))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B7_sub_17_p0 c4_B7_sub_17_p1) c4_B7_sub_17_p2)

private theorem c4_B7_sub_18_p0 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 50436156 93057074) (.lf 50436156 93057074)) (.spC (.lf 50068188 91290827) (.lf 50068188 91290827))) (.spC (.spC (.lf 49850259 90030038) (.lf 49850259 90030038)) (.spC (.lf 49704498 89009711) (.lf 49704498 89009711)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_18_p1 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 49656479 88238845) (.lf 49656479 88238845)) (.spC (.lf 49680725 87608440) (.lf 49680725 87608440))) (.spC (.spC (.lf 49753464 87123892) (.lf 49753464 87123892)) (.spC (.lf 49850639 86735193) (.lf 49850639 86735193)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_18 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 50436156 93057074) (.lf 50436156 93057074)) (.spC (.lf 50068188 91290827) (.lf 50068188 91290827))) (.spC (.spC (.lf 49850259 90030038) (.lf 49850259 90030038)) (.spC (.lf 49704498 89009711) (.lf 49704498 89009711)))) (.spC (.spC (.spC (.lf 49656479 88238845) (.lf 49656479 88238845)) (.spC (.lf 49680725 87608440) (.lf 49680725 87608440))) (.spC (.spC (.lf 49753464 87123892) (.lf 49753464 87123892)) (.spC (.lf 49850639 86735193) (.lf 49850639 86735193))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B7_sub_18_p0 c4_B7_sub_18_p1)

private theorem c4_B7_sub_19_p0 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 90129328 167343673) (.lf 90129328 167343673)) (.spC (.lf 90261417 165934714) (.lf 90261417 165934714))) (.spC (.spC (.lf 90614174 164875927) (.lf 90614174 164875927)) (.spC (.lf 90968482 164167312) (.lf 90968482 164167312)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_19_p1 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 91455223 163712896) (.lf 91455223 163712896)) (.spC (.lf 91947640 163444305) (.lf 91947640 163444305))) (.spC (.spC (.lf 92533592 163263396) (.lf 92533592 163263396)) (.spC (.lf 93122978 163172721) (.lf 93122978 163172721)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_19 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 90129328 167343673) (.lf 90129328 167343673)) (.spC (.lf 90261417 165934714) (.lf 90261417 165934714))) (.spC (.spC (.lf 90614174 164875927) (.lf 90614174 164875927)) (.spC (.lf 90968482 164167312) (.lf 90968482 164167312)))) (.spC (.spC (.spC (.lf 91455223 163712896) (.lf 91455223 163712896)) (.spC (.lf 91947640 163444305) (.lf 91947640 163444305))) (.spC (.spC (.lf 92533592 163263396) (.lf 92533592 163263396)) (.spC (.lf 93122978 163172721) (.lf 93122978 163172721))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B7_sub_19_p0 c4_B7_sub_19_p1)

private theorem c4_B7_sub_20_p0 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 142250097 267963291) (.lf 168592707 318014251)) (.spT (.lf 143365784 266579013) (.lf 169915003 317022529))) (.spC (.spT (.lf 144632611 265796678) (.lf 171416428 316685930)) (.spT (.lf 145766984 265229491) (.lf 172760870 316517875)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_20_p1 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 147048215 264935376) (.lf 174279366 316674562)) (.spT (.lf 148345700 266194149) (.lf 175817125 317016287))) (.spC (.spT (.lf 149511092 266225332) (.lf 177198331 317446725)) (.spT (.lf 150830307 266381412) (.lf 178761846 318054758)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_20 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 142250097 267963291) (.lf 168592707 318014251)) (.spT (.lf 143365784 266579013) (.lf 169915003 317022529))) (.spC (.spT (.lf 144632611 265796678) (.lf 171416428 316685930)) (.spT (.lf 145766984 265229491) (.lf 172760870 316517875)))) (.spC (.spC (.spT (.lf 147048215 264935376) (.lf 174279366 316674562)) (.spT (.lf 148345700 266194149) (.lf 175817125 317016287))) (.spC (.spT (.lf 149511092 266225332) (.lf 177198331 317446725)) (.spT (.lf 150830307 266381412) (.lf 178761846 318054758))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B7_sub_20_p0 c4_B7_sub_20_p1)

theorem c4_B7_sub_21 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 273872971 523002559) (.lf 324590187 626972854)) (.spT (.lf 279550495 522782267) (.lf 331319106 627613703))) (.spC (.spT (.lf 283745627 524635630) (.lf 337855258 630215398)) (.spT (.lf 290687965 528576650) (.lf 344519070 633547304)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_22 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 531078472 1054141744) (.lf 629426337 1272965744)) (.spT (.lf 553339246 1062705468) (.lf 655809477 1283016464))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_23 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1025229258 2179908953) (.lf 1025229258 2179908953)) (.lf 1203938946 2631386057)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B7_sub_25_p0 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15091570 26025688) (.lf 18754573 32326053)) (.spT (.lf 14996101 25800882) (.lf 18635931 32061390))) (.spC (.spT (.lf 14894028 25445108) (.lf 18509083 31807606)) (.spT (.lf 14720702 25236160) (.lf 18382926 31555291)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p1 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14563655 24951528) (.lf 18275959 31305279)) (.spT (.lf 14478653 24686522) (.lf 18169290 31074163))) (.spC (.spT (.lf 14393981 24494107) (.lf 18063035 30844393)) (.spT (.lf 14169676 24302748) (.lf 17957609 30615970)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p2 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14212103 23981067) (.lf 17834796 30390447)) (.spT (.lf 14128991 23809955) (.lf 17730499 30181853))) (.spC (.spT (.lf 13922331 23633307) (.lf 17644142 29974171)) (.spT (.lf 13854483 23475041) (.lf 17558157 29785003)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p3 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13787888 23183064) (.lf 17473759 29599209)) (.spT (.lf 13571542 23016213) (.lf 17371573 29394838))) (.spC (.spT (.lf 13518630 22804171) (.lf 17303846 29225521)) (.spT (.lf 13439727 22639660) (.lf 17202851 29023530)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p4 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13314908 22449441) (.lf 17128726 28872713)) (.spT (.lf 13263049 22307675) (.lf 17062012 28705929))) (.spC (.spT (.lf 13132102 22089777) (.lf 16978880 28523181)) (.spT (.lf 13080905 21965921) (.lf 16912685 28374243)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p5 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 13016929 21782541) (.lf 16829969 28225263)) (.spT (.spC (.lf 12953556 21666420) (.lf 12953556 21666420)) (.lf 16748032 28077775))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p6 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 12903116 21528211) (.lf 12903116 21528211)) (.lf 16682816 27914602)) (.spT (.spC (.lf 12787849 21341738) (.lf 12750385 21279297)) (.lf 16617713 27768119))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p7 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 12673353 21155950) (.spT (.lf 10747893 17917970) (.lf 12679542 21137385))) (.lf 16552951 27621946)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p8 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10716456 17851275) (.lf 12642455 21061273)) (.spT (.lf 10635851 17749760) (.lf 12605452 20999603))) (.lf 16496484 27492878)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p9 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10604716 17681944) (.lf 12568552 20922274)) (.spT (.lf 10578800 17616147) (.lf 12537837 20848558))) (.lf 16432115 27356113)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p10 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10550575 17559633) (.lf 12504385 20783420)) (.spT (.lf 10519740 17495965) (.lf 12467841 20710330))) (.lf 16376033 27219913)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p11 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10491305 17435669) (.lf 12434139 20641346)) (.spT (.lf 10460748 17384646) (.lf 12397923 20580986))) (.lf 16312356 27092512)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p12 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10386903 17276503) (.lf 12367661 20513351)) (.spT (.lf 10414912 17258832) (.lf 12343599 20441167))) (.lf 16256710 26973270)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p13 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10331306 17108348) (.lf 12301462 20375924)) (.spT (.lf 10306132 17056362) (.lf 12271488 20315976))) (.lf 16201214 26846423)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_25_p14 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10233174 17003960) (.lf 12241554 20255623)) (.spT (.lf 10255905 16952150) (.lf 12211682 20195879))) (.lf 16145920 26727935)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_25 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15091570 26025688) (.lf 18754573 32326053)) (.spT (.lf 14996101 25800882) (.lf 18635931 32061390))) (.spC (.spT (.lf 14894028 25445108) (.lf 18509083 31807606)) (.spT (.lf 14720702 25236160) (.lf 18382926 31555291)))) (.spC (.spC (.spT (.lf 14563655 24951528) (.lf 18275959 31305279)) (.spT (.lf 14478653 24686522) (.lf 18169290 31074163))) (.spC (.spT (.lf 14393981 24494107) (.lf 18063035 30844393)) (.spT (.lf 14169676 24302748) (.lf 17957609 30615970))))) (.spC (.spC (.spC (.spT (.lf 14212103 23981067) (.lf 17834796 30390447)) (.spT (.lf 14128991 23809955) (.lf 17730499 30181853))) (.spC (.spT (.lf 13922331 23633307) (.lf 17644142 29974171)) (.spT (.lf 13854483 23475041) (.lf 17558157 29785003)))) (.spC (.spC (.spT (.lf 13787888 23183064) (.lf 17473759 29599209)) (.spT (.lf 13571542 23016213) (.lf 17371573 29394838))) (.spC (.spT (.lf 13518630 22804171) (.lf 17303846 29225521)) (.spT (.lf 13439727 22639660) (.lf 17202851 29023530)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13314908 22449441) (.lf 17128726 28872713)) (.spT (.lf 13263049 22307675) (.lf 17062012 28705929))) (.spC (.spT (.lf 13132102 22089777) (.lf 16978880 28523181)) (.spT (.lf 13080905 21965921) (.lf 16912685 28374243)))) (.spC (.spC (.spT (.lf 13016929 21782541) (.lf 16829969 28225263)) (.spT (.spC (.lf 12953556 21666420) (.lf 12953556 21666420)) (.lf 16748032 28077775))) (.spC (.spT (.spC (.lf 12903116 21528211) (.lf 12903116 21528211)) (.lf 16682816 27914602)) (.spT (.spC (.lf 12787849 21341738) (.lf 12750385 21279297)) (.lf 16617713 27768119))))) (.spC (.spC (.spC (.spT (.spC (.lf 12673353 21155950) (.spT (.lf 10747893 17917970) (.lf 12679542 21137385))) (.lf 16552951 27621946)) (.spT (.spC (.spT (.lf 10716456 17851275) (.lf 12642455 21061273)) (.spT (.lf 10635851 17749760) (.lf 12605452 20999603))) (.lf 16496484 27492878))) (.spC (.spT (.spC (.spT (.lf 10604716 17681944) (.lf 12568552 20922274)) (.spT (.lf 10578800 17616147) (.lf 12537837 20848558))) (.lf 16432115 27356113)) (.spT (.spC (.spT (.lf 10550575 17559633) (.lf 12504385 20783420)) (.spT (.lf 10519740 17495965) (.lf 12467841 20710330))) (.lf 16376033 27219913)))) (.spC (.spC (.spT (.spC (.spT (.lf 10491305 17435669) (.lf 12434139 20641346)) (.spT (.lf 10460748 17384646) (.lf 12397923 20580986))) (.lf 16312356 27092512)) (.spT (.spC (.spT (.lf 10386903 17276503) (.lf 12367661 20513351)) (.spT (.lf 10414912 17258832) (.lf 12343599 20441167))) (.lf 16256710 26973270))) (.spC (.spT (.spC (.spT (.lf 10331306 17108348) (.lf 12301462 20375924)) (.spT (.lf 10306132 17056362) (.lf 12271488 20315976))) (.lf 16201214 26846423)) (.spT (.spC (.spT (.lf 10233174 17003960) (.lf 12241554 20255623)) (.spT (.lf 10255905 16952150) (.lf 12211682 20195879))) (.lf 16145920 26727935))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B7_sub_25_p0 c4_B7_sub_25_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B7_sub_25_p2 c4_B7_sub_25_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B7_sub_25_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) c4_B7_sub_25_p5 c4_B7_sub_25_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) c4_B7_sub_25_p7 c4_B7_sub_25_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) c4_B7_sub_25_p9 c4_B7_sub_25_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) c4_B7_sub_25_p11 c4_B7_sub_25_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) c4_B7_sub_25_p13 c4_B7_sub_25_p14)))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 30753552 56621048) (.lf 30753552 56621048)) (.lf 30365400 55576024)) (.spC (.lf 29867482 54257391) (.lf 29867482 54257391))) (.spC (.spC (.lf 29349479 52819846) (.lf 29349479 52819846)) (.spC (.lf 28894448 51625390) (.lf 28894448 51625390)))) (.spC (.spC (.spC (.lf 28652172 50695988) (.lf 28652172 50695988)) (.spC (.lf 28429415 49944182) (.lf 28429415 49944182))) (.spC (.spC (.lf 28236124 49280614) (.lf 28236124 49280614)) (.spC (.lf 28125827 48756701) (.lf 28125827 48756701))))) = true) ∧
    (evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 50436156 93057074) (.lf 50436156 93057074)) (.spC (.lf 50068188 91290827) (.lf 50068188 91290827))) (.spC (.spC (.lf 49850259 90030038) (.lf 49850259 90030038)) (.spC (.lf 49704498 89009711) (.lf 49704498 89009711)))) (.spC (.spC (.spC (.lf 49656479 88238845) (.lf 49656479 88238845)) (.spC (.lf 49680725 87608440) (.lf 49680725 87608440))) (.spC (.spC (.lf 49753464 87123892) (.lf 49753464 87123892)) (.spC (.lf 49850639 86735193) (.lf 49850639 86735193))))) = true) ∧
    (evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 90129328 167343673) (.lf 90129328 167343673)) (.spC (.lf 90261417 165934714) (.lf 90261417 165934714))) (.spC (.spC (.lf 90614174 164875927) (.lf 90614174 164875927)) (.spC (.lf 90968482 164167312) (.lf 90968482 164167312)))) (.spC (.spC (.spC (.lf 91455223 163712896) (.lf 91455223 163712896)) (.spC (.lf 91947640 163444305) (.lf 91947640 163444305))) (.spC (.spC (.lf 92533592 163263396) (.lf 92533592 163263396)) (.spC (.lf 93122978 163172721) (.lf 93122978 163172721))))) = true) ∧
    (evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 142250097 267963291) (.lf 168592707 318014251)) (.spT (.lf 143365784 266579013) (.lf 169915003 317022529))) (.spC (.spT (.lf 144632611 265796678) (.lf 171416428 316685930)) (.spT (.lf 145766984 265229491) (.lf 172760870 316517875)))) (.spC (.spC (.spT (.lf 147048215 264935376) (.lf 174279366 316674562)) (.spT (.lf 148345700 266194149) (.lf 175817125 317016287))) (.spC (.spT (.lf 149511092 266225332) (.lf 177198331 317446725)) (.spT (.lf 150830307 266381412) (.lf 178761846 318054758))))) = true) ∧
    (evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 273872971 523002559) (.lf 324590187 626972854)) (.spT (.lf 279550495 522782267) (.lf 331319106 627613703))) (.spC (.spT (.lf 283745627 524635630) (.lf 337855258 630215398)) (.spT (.lf 290687965 528576650) (.lf 344519070 633547304)))) = true) ∧
    (evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 531078472 1054141744) (.lf 629426337 1272965744)) (.spT (.lf 553339246 1062705468) (.lf 655809477 1283016464))) = true) ∧
    (evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1025229258 2179908953) (.lf 1025229258 2179908953)) (.lf 1203938946 2631386057)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15091570 26025688) (.lf 18754573 32326053)) (.spT (.lf 14996101 25800882) (.lf 18635931 32061390))) (.spC (.spT (.lf 14894028 25445108) (.lf 18509083 31807606)) (.spT (.lf 14720702 25236160) (.lf 18382926 31555291)))) (.spC (.spC (.spT (.lf 14563655 24951528) (.lf 18275959 31305279)) (.spT (.lf 14478653 24686522) (.lf 18169290 31074163))) (.spC (.spT (.lf 14393981 24494107) (.lf 18063035 30844393)) (.spT (.lf 14169676 24302748) (.lf 17957609 30615970))))) (.spC (.spC (.spC (.spT (.lf 14212103 23981067) (.lf 17834796 30390447)) (.spT (.lf 14128991 23809955) (.lf 17730499 30181853))) (.spC (.spT (.lf 13922331 23633307) (.lf 17644142 29974171)) (.spT (.lf 13854483 23475041) (.lf 17558157 29785003)))) (.spC (.spC (.spT (.lf 13787888 23183064) (.lf 17473759 29599209)) (.spT (.lf 13571542 23016213) (.lf 17371573 29394838))) (.spC (.spT (.lf 13518630 22804171) (.lf 17303846 29225521)) (.spT (.lf 13439727 22639660) (.lf 17202851 29023530)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13314908 22449441) (.lf 17128726 28872713)) (.spT (.lf 13263049 22307675) (.lf 17062012 28705929))) (.spC (.spT (.lf 13132102 22089777) (.lf 16978880 28523181)) (.spT (.lf 13080905 21965921) (.lf 16912685 28374243)))) (.spC (.spC (.spT (.lf 13016929 21782541) (.lf 16829969 28225263)) (.spT (.spC (.lf 12953556 21666420) (.lf 12953556 21666420)) (.lf 16748032 28077775))) (.spC (.spT (.spC (.lf 12903116 21528211) (.lf 12903116 21528211)) (.lf 16682816 27914602)) (.spT (.spC (.lf 12787849 21341738) (.lf 12750385 21279297)) (.lf 16617713 27768119))))) (.spC (.spC (.spC (.spT (.spC (.lf 12673353 21155950) (.spT (.lf 10747893 17917970) (.lf 12679542 21137385))) (.lf 16552951 27621946)) (.spT (.spC (.spT (.lf 10716456 17851275) (.lf 12642455 21061273)) (.spT (.lf 10635851 17749760) (.lf 12605452 20999603))) (.lf 16496484 27492878))) (.spC (.spT (.spC (.spT (.lf 10604716 17681944) (.lf 12568552 20922274)) (.spT (.lf 10578800 17616147) (.lf 12537837 20848558))) (.lf 16432115 27356113)) (.spT (.spC (.spT (.lf 10550575 17559633) (.lf 12504385 20783420)) (.spT (.lf 10519740 17495965) (.lf 12467841 20710330))) (.lf 16376033 27219913)))) (.spC (.spC (.spT (.spC (.spT (.lf 10491305 17435669) (.lf 12434139 20641346)) (.spT (.lf 10460748 17384646) (.lf 12397923 20580986))) (.lf 16312356 27092512)) (.spT (.spC (.spT (.lf 10386903 17276503) (.lf 12367661 20513351)) (.spT (.lf 10414912 17258832) (.lf 12343599 20441167))) (.lf 16256710 26973270))) (.spC (.spT (.spC (.spT (.lf 10331306 17108348) (.lf 12301462 20375924)) (.spT (.lf 10306132 17056362) (.lf 12271488 20315976))) (.lf 16201214 26846423)) (.spT (.spC (.spT (.lf 10233174 17003960) (.lf 12241554 20255623)) (.spT (.lf 10255905 16952150) (.lf 12211682 20195879))) (.lf 16145920 26727935))))))) = true) :=
  ⟨c4_B7_sub_17, c4_B7_sub_18, c4_B7_sub_19, c4_B7_sub_20, c4_B7_sub_21, c4_B7_sub_22, c4_B7_sub_23, c4_B7_bot_s0_3, c4_B7_sub_25⟩

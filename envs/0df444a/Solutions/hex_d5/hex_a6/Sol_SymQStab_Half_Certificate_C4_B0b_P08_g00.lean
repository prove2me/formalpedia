-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P08_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:12:04.498226+00:00
-- url     : https://prove2.me/submissions/8ce386b3-f96d-42eb-ab06-2767939dda91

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

private theorem c4_B0b_sub_125_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14371542 14371542) (.lf 15475362 15727422)) (.spT (.lf 14355494 14355494) (.lf 15460264 15712324))) (.lf 20533673 20533673)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14339503 14339503) (.lf 15445177 15700895)) (.spT (.lf 14323569 14323569) (.lf 15430101 15685819))) (.lf 20501798 20501798)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25469803 25469803) (.lf 30405933 30405933)) (.spT (.lf 25438013 25438013) (.lf 30374228 30374228))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14307692 14307692) (.lf 15415051 15663567)) (.spT (.lf 14291871 14291871) (.lf 15392481 15648520))) (.lf 20470180 20470180)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14276106 14276106) (.lf 15384958 15636300)) (.spT (.lf 14260396 14260396) (.lf 15369934 15621276))) (.lf 20438816 20438816)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25406504 25406504) (.lf 30342829 30342829)) (.spT (.lf 25375273 25375273) (.lf 30311730 30311730))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14244742 14244742) (.lf 15354990 15604320)) (.spT (.lf 14229143 14229143) (.lf 15332497 15581827))) (.lf 20407703 20407703)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14213598 14213598) (.lf 15327676 15574365)) (.spT (.lf 14198109 14198109) (.lf 15305267 15551956))) (.lf 20376840 20376840)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25344317 25344317) (.lf 30280931 30280931)) (.spT (.lf 25313634 25313634) (.lf 30250428 30250428))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14182673 14182673) (.lf 15290313 15537358)) (.spT (.lf 14167292 14167292) (.lf 15275403 15522448))) (.lf 20346223 20346223)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14151964 14151964) (.lf 15260471 15505133)) (.spT (.lf 14136689 14136689) (.lf 15245576 15490237))) (.lf 20315850 20315850)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_125_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25283220 25283220) (.lf 30220218 30220218)) (.spT (.lf 25253074 25253074) (.lf 30190297 30190297))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_125 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14371542 14371542) (.lf 15475362 15727422)) (.spT (.lf 14355494 14355494) (.lf 15460264 15712324))) (.lf 20533673 20533673)) (.spT (.spC (.spT (.lf 14339503 14339503) (.lf 15445177 15700895)) (.spT (.lf 14323569 14323569) (.lf 15430101 15685819))) (.lf 20501798 20501798))) (.spC (.spT (.lf 25469803 25469803) (.lf 30405933 30405933)) (.spT (.lf 25438013 25438013) (.lf 30374228 30374228)))) (.spT (.spC (.spT (.spC (.spT (.lf 14307692 14307692) (.lf 15415051 15663567)) (.spT (.lf 14291871 14291871) (.lf 15392481 15648520))) (.lf 20470180 20470180)) (.spT (.spC (.spT (.lf 14276106 14276106) (.lf 15384958 15636300)) (.spT (.lf 14260396 14260396) (.lf 15369934 15621276))) (.lf 20438816 20438816))) (.spC (.spT (.lf 25406504 25406504) (.lf 30342829 30342829)) (.spT (.lf 25375273 25375273) (.lf 30311730 30311730))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14244742 14244742) (.lf 15354990 15604320)) (.spT (.lf 14229143 14229143) (.lf 15332497 15581827))) (.lf 20407703 20407703)) (.spT (.spC (.spT (.lf 14213598 14213598) (.lf 15327676 15574365)) (.spT (.lf 14198109 14198109) (.lf 15305267 15551956))) (.lf 20376840 20376840))) (.spC (.spT (.lf 25344317 25344317) (.lf 30280931 30280931)) (.spT (.lf 25313634 25313634) (.lf 30250428 30250428)))) (.spT (.spC (.spT (.spC (.spT (.lf 14182673 14182673) (.lf 15290313 15537358)) (.spT (.lf 14167292 14167292) (.lf 15275403 15522448))) (.lf 20346223 20346223)) (.spT (.spC (.spT (.lf 14151964 14151964) (.lf 15260471 15505133)) (.spT (.lf 14136689 14136689) (.lf 15245576 15490237))) (.lf 20315850 20315850))) (.spC (.spT (.lf 25283220 25283220) (.lf 30220218 30220218)) (.spT (.lf 25253074 25253074) (.lf 30190297 30190297)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩) (by decide +kernel) c4_B0b_sub_125_p0 c4_B0b_sub_125_p1) c4_B0b_sub_125_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩) (by decide +kernel) c4_B0b_sub_125_p3 c4_B0b_sub_125_p4) c4_B0b_sub_125_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩) (by decide +kernel) c4_B0b_sub_125_p6 c4_B0b_sub_125_p7) c4_B0b_sub_125_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩) (by decide +kernel) c4_B0b_sub_125_p9 c4_B0b_sub_125_p10) c4_B0b_sub_125_p11)))

private theorem c4_B0b_sub_126_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14121468 14121468) (.lf 15230904 15477957)) (.spT (.lf 14106300 14106300) (.lf 15216044 15463098))) (.lf 20285719 20285719)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14091184 14091184) (.lf 15201185 15447097)) (.spT (.lf 14076121 14076121) (.lf 15186347 15432259))) (.lf 20255827 20255827)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25223191 25223191) (.lf 30160664 30160664)) (.spT (.lf 25193571 25193571) (.lf 30131316 30131316))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14061110 14061110) (.lf 15171542 15416563)) (.spT (.lf 14046151 14046151) (.lf 15156726 15394339))) (.lf 20226172 20226172)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14031243 14031243) (.lf 15141910 15387012)) (.spT (.lf 14016387 14016387) (.lf 15127123 15364832))) (.lf 20196752 20196752)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25164210 25164210) (.lf 30102249 30102249)) (.spT (.lf 25135106 25135106) (.lf 30073461 30073461))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14001582 14001582) (.lf 15111489 15354596)) (.spT (.lf 13986828 13986828) (.lf 15096724 15339831))) (.lf 20167564 20167564)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13972125 13972125) (.lf 15077244 15323983)) (.spT (.lf 13957472 13957472) (.lf 15069889 15309274))) (.lf 20138607 20138607)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25106257 25106257) (.lf 30044949 30044949)) (.spT (.lf 25077659 25077659) (.lf 30016711 30016711))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13942869 13942869) (.lf 15062506 15298570)) (.spT (.lf 13928315 13928315) (.lf 15040484 15276549))) (.lf 20109877 20109877)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13913812 13913812) (.lf 15025793 15261929)) (.spT (.lf 13899358 13899358) (.lf 15011134 15247270))) (.lf 20081374 20081374)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_126_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25049311 25049311) (.lf 29988744 29988744)) (.spT (.lf 25021210 25021210) (.lf 29961046 29961046))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_126 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14121468 14121468) (.lf 15230904 15477957)) (.spT (.lf 14106300 14106300) (.lf 15216044 15463098))) (.lf 20285719 20285719)) (.spT (.spC (.spT (.lf 14091184 14091184) (.lf 15201185 15447097)) (.spT (.lf 14076121 14076121) (.lf 15186347 15432259))) (.lf 20255827 20255827))) (.spC (.spT (.lf 25223191 25223191) (.lf 30160664 30160664)) (.spT (.lf 25193571 25193571) (.lf 30131316 30131316)))) (.spT (.spC (.spT (.spC (.spT (.lf 14061110 14061110) (.lf 15171542 15416563)) (.spT (.lf 14046151 14046151) (.lf 15156726 15394339))) (.lf 20226172 20226172)) (.spT (.spC (.spT (.lf 14031243 14031243) (.lf 15141910 15387012)) (.spT (.lf 14016387 14016387) (.lf 15127123 15364832))) (.lf 20196752 20196752))) (.spC (.spT (.lf 25164210 25164210) (.lf 30102249 30102249)) (.spT (.lf 25135106 25135106) (.lf 30073461 30073461))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14001582 14001582) (.lf 15111489 15354596)) (.spT (.lf 13986828 13986828) (.lf 15096724 15339831))) (.lf 20167564 20167564)) (.spT (.spC (.spT (.lf 13972125 13972125) (.lf 15077244 15323983)) (.spT (.lf 13957472 13957472) (.lf 15069889 15309274))) (.lf 20138607 20138607))) (.spC (.spT (.lf 25106257 25106257) (.lf 30044949 30044949)) (.spT (.lf 25077659 25077659) (.lf 30016711 30016711)))) (.spT (.spC (.spT (.spC (.spT (.lf 13942869 13942869) (.lf 15062506 15298570)) (.spT (.lf 13928315 13928315) (.lf 15040484 15276549))) (.lf 20109877 20109877)) (.spT (.spC (.spT (.lf 13913812 13913812) (.lf 15025793 15261929)) (.spT (.lf 13899358 13899358) (.lf 15011134 15247270))) (.lf 20081374 20081374))) (.spC (.spT (.lf 25049311 25049311) (.lf 29988744 29988744)) (.spT (.lf 25021210 25021210) (.lf 29961046 29961046)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩) (by decide +kernel) c4_B0b_sub_126_p0 c4_B0b_sub_126_p1) c4_B0b_sub_126_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩) (by decide +kernel) c4_B0b_sub_126_p3 c4_B0b_sub_126_p4) c4_B0b_sub_126_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩) (by decide +kernel) c4_B0b_sub_126_p6 c4_B0b_sub_126_p7) c4_B0b_sub_126_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩) (by decide +kernel) c4_B0b_sub_126_p9 c4_B0b_sub_126_p10) c4_B0b_sub_126_p11)))

private theorem c4_B0b_sub_127_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13884953 13884953) (.lf 14996247 15236325)) (.spT (.lf 13870597 13870597) (.lf 14981610 15221687))) (.lf 20053094 20053094)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13856290 13856290) (.lf 14966983 15207121)) (.spT (.lf 13842031 13842031) (.lf 14952367 15192505))) (.lf 20025035 20025035)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24993353 24993353) (.lf 29933613 29933613)) (.spT (.lf 24965739 24965739) (.lf 29906443 29906443))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13827821 13827821) (.lf 14945073 15180716)) (.spT (.lf 13813658 13813658) (.lf 14930485 15166128))) (.lf 19997196 19997196)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13799544 13799544) (.lf 14911071 15146771)) (.spT (.lf 13785477 13785477) (.lf 14903801 15139501))) (.lf 19969574 19969574)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24938365 24938365) (.lf 29879535 29879535)) (.spT (.lf 24911229 24911229) (.lf 29852885 29852885))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13771457 13771457) (.lf 14889289 15125324)) (.spT (.lf 13757484 13757484) (.lf 14874777 15110812))) (.lf 19942167 19942167)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13743558 13743558) (.lf 14857738 15089086)) (.spT (.lf 13729679 13729679) (.lf 14850480 15081828))) (.lf 19914973 19914973)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24884329 24884329) (.lf 29826491 29826491)) (.spT (.lf 24857662 24857662) (.lf 29800350 29800350))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13715846 13715846) (.lf 14829282 15065612)) (.spT (.lf 13702060 13702060) (.lf 14822048 15051144))) (.lf 19887991 19887991)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13688319 13688319) (.lf 14800403 15036813)) (.spT (.lf 13674625 13674625) (.lf 14793183 15022373))) (.lf 19861218 19861218)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_127_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24831226 24831226) (.lf 29774461 29774461)) (.spT (.lf 24805019 24805019) (.lf 29748821 29748821))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_127 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13884953 13884953) (.lf 14996247 15236325)) (.spT (.lf 13870597 13870597) (.lf 14981610 15221687))) (.lf 20053094 20053094)) (.spT (.spC (.spT (.lf 13856290 13856290) (.lf 14966983 15207121)) (.spT (.lf 13842031 13842031) (.lf 14952367 15192505))) (.lf 20025035 20025035))) (.spC (.spT (.lf 24993353 24993353) (.lf 29933613 29933613)) (.spT (.lf 24965739 24965739) (.lf 29906443 29906443)))) (.spT (.spC (.spT (.spC (.spT (.lf 13827821 13827821) (.lf 14945073 15180716)) (.spT (.lf 13813658 13813658) (.lf 14930485 15166128))) (.lf 19997196 19997196)) (.spT (.spC (.spT (.lf 13799544 13799544) (.lf 14911071 15146771)) (.spT (.lf 13785477 13785477) (.lf 14903801 15139501))) (.lf 19969574 19969574))) (.spC (.spT (.lf 24938365 24938365) (.lf 29879535 29879535)) (.spT (.lf 24911229 24911229) (.lf 29852885 29852885))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13771457 13771457) (.lf 14889289 15125324)) (.spT (.lf 13757484 13757484) (.lf 14874777 15110812))) (.lf 19942167 19942167)) (.spT (.spC (.spT (.lf 13743558 13743558) (.lf 14857738 15089086)) (.spT (.lf 13729679 13729679) (.lf 14850480 15081828))) (.lf 19914973 19914973))) (.spC (.spT (.lf 24884329 24884329) (.lf 29826491 29826491)) (.spT (.lf 24857662 24857662) (.lf 29800350 29800350)))) (.spT (.spC (.spT (.spC (.spT (.lf 13715846 13715846) (.lf 14829282 15065612)) (.spT (.lf 13702060 13702060) (.lf 14822048 15051144))) (.lf 19887991 19887991)) (.spT (.spC (.spT (.lf 13688319 13688319) (.lf 14800403 15036813)) (.spT (.lf 13674625 13674625) (.lf 14793183 15022373))) (.lf 19861218 19861218))) (.spC (.spT (.lf 24831226 24831226) (.lf 29774461 29774461)) (.spT (.lf 24805019 24805019) (.lf 29748821 29748821)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩) (by decide +kernel) c4_B0b_sub_127_p0 c4_B0b_sub_127_p1) c4_B0b_sub_127_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩) (by decide +kernel) c4_B0b_sub_127_p3 c4_B0b_sub_127_p4) c4_B0b_sub_127_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩) (by decide +kernel) c4_B0b_sub_127_p6 c4_B0b_sub_127_p7) c4_B0b_sub_127_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩) (by decide +kernel) c4_B0b_sub_127_p9 c4_B0b_sub_127_p10) c4_B0b_sub_127_p11)))

private theorem c4_B0b_sub_128_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13660975 13660975) (.lf 14779313 15008376)) (.spT (.lf 13647372 13647372) (.lf 14764894 14993958))) (.lf 19834652 19834652)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13633813 13633813) (.lf 14755246 14979624)) (.spT (.lf 13620299 13620299) (.lf 14748031 14972409))) (.lf 19808292 19808292)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24779040 24779040) (.lf 29723427 29723427)) (.spT (.lf 24753285 24753285) (.lf 29698278 29698278))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13606830 13606830) (.lf 14726459 14958352)) (.spT (.lf 13593406 13593406) (.lf 14719258 14943949))) (.lf 19782135 19782135)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13580026 13580026) (.lf 14695349 14921334)) (.spT (.lf 13566690 13566690) (.lf 14688187 14914173))) (.lf 19756180 19756180)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24727753 24727753) (.lf 29673371 29673371)) (.spT (.lf 24702442 24702442) (.lf 29648704 29648704))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13553397 13553397) (.lf 14673836 14897644)) (.spT (.lf 13540149 13540149) (.lf 14659534 14883343))) (.lf 19730424 19730424)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13526944 13526944) (.lf 14652352 14876223)) (.spT (.lf 13513782 13513782) (.lf 14638071 14861942))) (.lf 19565162 19831876)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24677350 24677350) (.lf 29624275 29624275)) (.spT (.lf 24652474 24652474) (.lf 29600081 29600081))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13500664 13500664) (.lf 14616642 14840786)) (.spT (.lf 13487588 13487588) (.lf 14616642 14840786))) (.spC (.lf 19536520 19870122) (.lf 19673196 19673196))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13474555 13474555) (.lf 14595231 14824054)) (.spT (.lf 13461565 13461565) (.lf 14588112 14809814))) (.spC (.lf 19507902 19841406) (.lf 19648077 19648077))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_128_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24627813 24627813) (.lf 29576121 29576121)) (.spT (.lf 24603366 24603366) (.lf 29552393 29552393))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_128 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13660975 13660975) (.lf 14779313 15008376)) (.spT (.lf 13647372 13647372) (.lf 14764894 14993958))) (.lf 19834652 19834652)) (.spT (.spC (.spT (.lf 13633813 13633813) (.lf 14755246 14979624)) (.spT (.lf 13620299 13620299) (.lf 14748031 14972409))) (.lf 19808292 19808292))) (.spC (.spT (.lf 24779040 24779040) (.lf 29723427 29723427)) (.spT (.lf 24753285 24753285) (.lf 29698278 29698278)))) (.spT (.spC (.spT (.spC (.spT (.lf 13606830 13606830) (.lf 14726459 14958352)) (.spT (.lf 13593406 13593406) (.lf 14719258 14943949))) (.lf 19782135 19782135)) (.spT (.spC (.spT (.lf 13580026 13580026) (.lf 14695349 14921334)) (.spT (.lf 13566690 13566690) (.lf 14688187 14914173))) (.lf 19756180 19756180))) (.spC (.spT (.lf 24727753 24727753) (.lf 29673371 29673371)) (.spT (.lf 24702442 24702442) (.lf 29648704 29648704))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13553397 13553397) (.lf 14673836 14897644)) (.spT (.lf 13540149 13540149) (.lf 14659534 14883343))) (.lf 19730424 19730424)) (.spT (.spC (.spT (.lf 13526944 13526944) (.lf 14652352 14876223)) (.spT (.lf 13513782 13513782) (.lf 14638071 14861942))) (.lf 19565162 19831876))) (.spC (.spT (.lf 24677350 24677350) (.lf 29624275 29624275)) (.spT (.lf 24652474 24652474) (.lf 29600081 29600081)))) (.spT (.spC (.spT (.spC (.spT (.lf 13500664 13500664) (.lf 14616642 14840786)) (.spT (.lf 13487588 13487588) (.lf 14616642 14840786))) (.spC (.lf 19536520 19870122) (.lf 19673196 19673196))) (.spT (.spC (.spT (.lf 13474555 13474555) (.lf 14595231 14824054)) (.spT (.lf 13461565 13461565) (.lf 14588112 14809814))) (.spC (.lf 19507902 19841406) (.lf 19648077 19648077)))) (.spC (.spT (.lf 24627813 24627813) (.lf 29576121 29576121)) (.spT (.lf 24603366 24603366) (.lf 29552393 29552393)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩) (by decide +kernel) c4_B0b_sub_128_p0 c4_B0b_sub_128_p1) c4_B0b_sub_128_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩) (by decide +kernel) c4_B0b_sub_128_p3 c4_B0b_sub_128_p4) c4_B0b_sub_128_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩) (by decide +kernel) c4_B0b_sub_128_p6 c4_B0b_sub_128_p7) c4_B0b_sub_128_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩) (by decide +kernel) c4_B0b_sub_128_p9 c4_B0b_sub_128_p10) c4_B0b_sub_128_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14371542 14371542) (.lf 15475362 15727422)) (.spT (.lf 14355494 14355494) (.lf 15460264 15712324))) (.lf 20533673 20533673)) (.spT (.spC (.spT (.lf 14339503 14339503) (.lf 15445177 15700895)) (.spT (.lf 14323569 14323569) (.lf 15430101 15685819))) (.lf 20501798 20501798))) (.spC (.spT (.lf 25469803 25469803) (.lf 30405933 30405933)) (.spT (.lf 25438013 25438013) (.lf 30374228 30374228)))) (.spT (.spC (.spT (.spC (.spT (.lf 14307692 14307692) (.lf 15415051 15663567)) (.spT (.lf 14291871 14291871) (.lf 15392481 15648520))) (.lf 20470180 20470180)) (.spT (.spC (.spT (.lf 14276106 14276106) (.lf 15384958 15636300)) (.spT (.lf 14260396 14260396) (.lf 15369934 15621276))) (.lf 20438816 20438816))) (.spC (.spT (.lf 25406504 25406504) (.lf 30342829 30342829)) (.spT (.lf 25375273 25375273) (.lf 30311730 30311730))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14244742 14244742) (.lf 15354990 15604320)) (.spT (.lf 14229143 14229143) (.lf 15332497 15581827))) (.lf 20407703 20407703)) (.spT (.spC (.spT (.lf 14213598 14213598) (.lf 15327676 15574365)) (.spT (.lf 14198109 14198109) (.lf 15305267 15551956))) (.lf 20376840 20376840))) (.spC (.spT (.lf 25344317 25344317) (.lf 30280931 30280931)) (.spT (.lf 25313634 25313634) (.lf 30250428 30250428)))) (.spT (.spC (.spT (.spC (.spT (.lf 14182673 14182673) (.lf 15290313 15537358)) (.spT (.lf 14167292 14167292) (.lf 15275403 15522448))) (.lf 20346223 20346223)) (.spT (.spC (.spT (.lf 14151964 14151964) (.lf 15260471 15505133)) (.spT (.lf 14136689 14136689) (.lf 15245576 15490237))) (.lf 20315850 20315850))) (.spC (.spT (.lf 25283220 25283220) (.lf 30220218 30220218)) (.spT (.lf 25253074 25253074) (.lf 30190297 30190297)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14121468 14121468) (.lf 15230904 15477957)) (.spT (.lf 14106300 14106300) (.lf 15216044 15463098))) (.lf 20285719 20285719)) (.spT (.spC (.spT (.lf 14091184 14091184) (.lf 15201185 15447097)) (.spT (.lf 14076121 14076121) (.lf 15186347 15432259))) (.lf 20255827 20255827))) (.spC (.spT (.lf 25223191 25223191) (.lf 30160664 30160664)) (.spT (.lf 25193571 25193571) (.lf 30131316 30131316)))) (.spT (.spC (.spT (.spC (.spT (.lf 14061110 14061110) (.lf 15171542 15416563)) (.spT (.lf 14046151 14046151) (.lf 15156726 15394339))) (.lf 20226172 20226172)) (.spT (.spC (.spT (.lf 14031243 14031243) (.lf 15141910 15387012)) (.spT (.lf 14016387 14016387) (.lf 15127123 15364832))) (.lf 20196752 20196752))) (.spC (.spT (.lf 25164210 25164210) (.lf 30102249 30102249)) (.spT (.lf 25135106 25135106) (.lf 30073461 30073461))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14001582 14001582) (.lf 15111489 15354596)) (.spT (.lf 13986828 13986828) (.lf 15096724 15339831))) (.lf 20167564 20167564)) (.spT (.spC (.spT (.lf 13972125 13972125) (.lf 15077244 15323983)) (.spT (.lf 13957472 13957472) (.lf 15069889 15309274))) (.lf 20138607 20138607))) (.spC (.spT (.lf 25106257 25106257) (.lf 30044949 30044949)) (.spT (.lf 25077659 25077659) (.lf 30016711 30016711)))) (.spT (.spC (.spT (.spC (.spT (.lf 13942869 13942869) (.lf 15062506 15298570)) (.spT (.lf 13928315 13928315) (.lf 15040484 15276549))) (.lf 20109877 20109877)) (.spT (.spC (.spT (.lf 13913812 13913812) (.lf 15025793 15261929)) (.spT (.lf 13899358 13899358) (.lf 15011134 15247270))) (.lf 20081374 20081374))) (.spC (.spT (.lf 25049311 25049311) (.lf 29988744 29988744)) (.spT (.lf 25021210 25021210) (.lf 29961046 29961046)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13884953 13884953) (.lf 14996247 15236325)) (.spT (.lf 13870597 13870597) (.lf 14981610 15221687))) (.lf 20053094 20053094)) (.spT (.spC (.spT (.lf 13856290 13856290) (.lf 14966983 15207121)) (.spT (.lf 13842031 13842031) (.lf 14952367 15192505))) (.lf 20025035 20025035))) (.spC (.spT (.lf 24993353 24993353) (.lf 29933613 29933613)) (.spT (.lf 24965739 24965739) (.lf 29906443 29906443)))) (.spT (.spC (.spT (.spC (.spT (.lf 13827821 13827821) (.lf 14945073 15180716)) (.spT (.lf 13813658 13813658) (.lf 14930485 15166128))) (.lf 19997196 19997196)) (.spT (.spC (.spT (.lf 13799544 13799544) (.lf 14911071 15146771)) (.spT (.lf 13785477 13785477) (.lf 14903801 15139501))) (.lf 19969574 19969574))) (.spC (.spT (.lf 24938365 24938365) (.lf 29879535 29879535)) (.spT (.lf 24911229 24911229) (.lf 29852885 29852885))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13771457 13771457) (.lf 14889289 15125324)) (.spT (.lf 13757484 13757484) (.lf 14874777 15110812))) (.lf 19942167 19942167)) (.spT (.spC (.spT (.lf 13743558 13743558) (.lf 14857738 15089086)) (.spT (.lf 13729679 13729679) (.lf 14850480 15081828))) (.lf 19914973 19914973))) (.spC (.spT (.lf 24884329 24884329) (.lf 29826491 29826491)) (.spT (.lf 24857662 24857662) (.lf 29800350 29800350)))) (.spT (.spC (.spT (.spC (.spT (.lf 13715846 13715846) (.lf 14829282 15065612)) (.spT (.lf 13702060 13702060) (.lf 14822048 15051144))) (.lf 19887991 19887991)) (.spT (.spC (.spT (.lf 13688319 13688319) (.lf 14800403 15036813)) (.spT (.lf 13674625 13674625) (.lf 14793183 15022373))) (.lf 19861218 19861218))) (.spC (.spT (.lf 24831226 24831226) (.lf 29774461 29774461)) (.spT (.lf 24805019 24805019) (.lf 29748821 29748821)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13660975 13660975) (.lf 14779313 15008376)) (.spT (.lf 13647372 13647372) (.lf 14764894 14993958))) (.lf 19834652 19834652)) (.spT (.spC (.spT (.lf 13633813 13633813) (.lf 14755246 14979624)) (.spT (.lf 13620299 13620299) (.lf 14748031 14972409))) (.lf 19808292 19808292))) (.spC (.spT (.lf 24779040 24779040) (.lf 29723427 29723427)) (.spT (.lf 24753285 24753285) (.lf 29698278 29698278)))) (.spT (.spC (.spT (.spC (.spT (.lf 13606830 13606830) (.lf 14726459 14958352)) (.spT (.lf 13593406 13593406) (.lf 14719258 14943949))) (.lf 19782135 19782135)) (.spT (.spC (.spT (.lf 13580026 13580026) (.lf 14695349 14921334)) (.spT (.lf 13566690 13566690) (.lf 14688187 14914173))) (.lf 19756180 19756180))) (.spC (.spT (.lf 24727753 24727753) (.lf 29673371 29673371)) (.spT (.lf 24702442 24702442) (.lf 29648704 29648704))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13553397 13553397) (.lf 14673836 14897644)) (.spT (.lf 13540149 13540149) (.lf 14659534 14883343))) (.lf 19730424 19730424)) (.spT (.spC (.spT (.lf 13526944 13526944) (.lf 14652352 14876223)) (.spT (.lf 13513782 13513782) (.lf 14638071 14861942))) (.lf 19565162 19831876))) (.spC (.spT (.lf 24677350 24677350) (.lf 29624275 29624275)) (.spT (.lf 24652474 24652474) (.lf 29600081 29600081)))) (.spT (.spC (.spT (.spC (.spT (.lf 13500664 13500664) (.lf 14616642 14840786)) (.spT (.lf 13487588 13487588) (.lf 14616642 14840786))) (.spC (.lf 19536520 19870122) (.lf 19673196 19673196))) (.spT (.spC (.spT (.lf 13474555 13474555) (.lf 14595231 14824054)) (.spT (.lf 13461565 13461565) (.lf 14588112 14809814))) (.spC (.lf 19507902 19841406) (.lf 19648077 19648077)))) (.spC (.spT (.lf 24627813 24627813) (.lf 29576121 29576121)) (.spT (.lf 24603366 24603366) (.lf 29552393 29552393)))))) = true) :=
  ⟨c4_B0b_sub_125, c4_B0b_sub_126, c4_B0b_sub_127, c4_B0b_sub_128⟩

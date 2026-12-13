-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:05:13.294244+00:00
-- url     : https://prove2.me/submissions/f73fabba-d6cb-4170-ae20-78a475663efd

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_21_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9857790 9857790) (.lf 10666948 11244833)) (.spT (.lf 9839971 9839971) (.lf 10635909 11224140))) (.lf 15351606 15351606)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9822233 9822233) (.lf 10630622 11212910)) (.spT (.lf 9804576 9804576) (.lf 10615141 11197428))) (.lf 15318880 15318880)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19753795 19753795) (.lf 21339703 22571129)) (.spT (.lf 19723268 19723268) (.lf 21308474 22539900))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9786999 9786999) (.lf 10601231 11184685)) (.spT (.lf 9769503 9769503) (.lf 10580646 11158954))) (.lf 15286472 15286472)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9752086 9752086) (.lf 10565137 11142617)) (.spT (.lf 9734748 9734748) (.lf 10549728 11127208))) (.lf 15254380 15254380)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19693057 19693057) (.lf 21279356 22501561)) (.spT (.lf 19663157 19663157) (.lf 21258575 22480781))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9717489 9717489) (.lf 10532389 11105009)) (.spT (.lf 9700307 9700307) (.lf 10511898 11089641))) (.lf 15222597 15222597)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9683203 9683203) (.lf 10499839 11070592)) (.spT (.lf 9666175 9666175) (.lf 10479312 11050064))) (.lf 15191121 15191121)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p8 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19633565 19633565) (.lf 21229462 22450633)) (.spT (.lf 19604275 19604275) (.lf 21198365 22419535))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p9 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9649224 9649224) (.lf 10463984 11033821)) (.spT (.lf 9632349 9632349) (.lf 10453745 11023583))) (.lf 15159947 15159947)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p10 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9615548 9615548) (.lf 10435201 11002463)) (.spT (.lf 9598823 9598823) (.lf 10419952 10982131))) (.lf 15129071 15129071)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_21_p11 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19575283 19575283) (.lf 21177668 22389681)) (.spT (.lf 19546586 19546586) (.lf 21146676 22358689))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_21 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9857790 9857790) (.lf 10666948 11244833)) (.spT (.lf 9839971 9839971) (.lf 10635909 11224140))) (.lf 15351606 15351606)) (.spT (.spC (.spT (.lf 9822233 9822233) (.lf 10630622 11212910)) (.spT (.lf 9804576 9804576) (.lf 10615141 11197428))) (.lf 15318880 15318880))) (.spC (.spT (.lf 19753795 19753795) (.lf 21339703 22571129)) (.spT (.lf 19723268 19723268) (.lf 21308474 22539900)))) (.spT (.spC (.spT (.spC (.spT (.lf 9786999 9786999) (.lf 10601231 11184685)) (.spT (.lf 9769503 9769503) (.lf 10580646 11158954))) (.lf 15286472 15286472)) (.spT (.spC (.spT (.lf 9752086 9752086) (.lf 10565137 11142617)) (.spT (.lf 9734748 9734748) (.lf 10549728 11127208))) (.lf 15254380 15254380))) (.spC (.spT (.lf 19693057 19693057) (.lf 21279356 22501561)) (.spT (.lf 19663157 19663157) (.lf 21258575 22480781))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9717489 9717489) (.lf 10532389 11105009)) (.spT (.lf 9700307 9700307) (.lf 10511898 11089641))) (.lf 15222597 15222597)) (.spT (.spC (.spT (.lf 9683203 9683203) (.lf 10499839 11070592)) (.spT (.lf 9666175 9666175) (.lf 10479312 11050064))) (.lf 15191121 15191121))) (.spC (.spT (.lf 19633565 19633565) (.lf 21229462 22450633)) (.spT (.lf 19604275 19604275) (.lf 21198365 22419535)))) (.spT (.spC (.spT (.spC (.spT (.lf 9649224 9649224) (.lf 10463984 11033821)) (.spT (.lf 9632349 9632349) (.lf 10453745 11023583))) (.lf 15159947 15159947)) (.spT (.spC (.spT (.lf 9615548 9615548) (.lf 10435201 11002463)) (.spT (.lf 9598823 9598823) (.lf 10419952 10982131))) (.lf 15129071 15129071))) (.spC (.spT (.lf 19575283 19575283) (.lf 21177668 22389681)) (.spT (.lf 19546586 19546586) (.lf 21146676 22358689)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩) (by decide +kernel) c4_B0d_sub_21_p0 c4_B0d_sub_21_p1) c4_B0d_sub_21_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩) (by decide +kernel) c4_B0d_sub_21_p3 c4_B0d_sub_21_p4) c4_B0d_sub_21_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩) (by decide +kernel) c4_B0d_sub_21_p6 c4_B0d_sub_21_p7) c4_B0d_sub_21_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩) (by decide +kernel) c4_B0d_sub_21_p9 c4_B0d_sub_21_p10) c4_B0d_sub_21_p11)))

private theorem c4_B0d_sub_22_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9582172 9582172) (.lf 10406996 10970280)) (.spT (.lf 9565594 9565594) (.lf 10386709 10949994))) (.lf 15098488 15098488)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9549090 9549090) (.lf 10366423 10935676)) (.spT (.lf 9532659 9532659) (.lf 10356299 10920491))) (.lf 15068195 15068195)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19518180 19518180) (.lf 21120352 22331267)) (.spT (.lf 19490059 19490059) (.lf 21099766 22300390))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9516299 9516299) (.lf 10337300 10900475)) (.spT (.lf 9500012 9500012) (.lf 10327205 10885333))) (.lf 15038188 15038188)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9483796 9483796) (.lf 10307113 10865548)) (.spT (.lf 9467651 9467651) (.lf 10292007 10850442))) (.lf 15008464 15008464)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19462222 19462222) (.lf 21072667 22274613)) (.spT (.lf 19434663 19434663) (.lf 21041783 22243730))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9451576 9451576) (.lf 10276926 10834335)) (.spT (.lf 9435571 9435571) (.lf 10261864 10819273))) (.lf 14979017 14979017)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9419636 9419636) (.lf 10251863 10803460)) (.spT (.lf 9403770 9403770) (.lf 10231820 10783417))) (.lf 14949845 14949845)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p8 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19407379 19407379) (.lf 21021214 22214194)) (.spT (.lf 19380366 19380366) (.lf 21000686 22193665))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p9 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9387972 9387972) (.lf 10216881 10769653)) (.spT (.lf 9372242 9372242) (.lf 10206884 10759656))) (.lf 14920944 14920944)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p10 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9356580 9356580) (.lf 10188549 10733976)) (.spT (.lf 9340986 9340986) (.lf 10178618 10724045))) (.lf 14892311 14892311)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_22_p11 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19353621 19353621) (.lf 20969963 22162052)) (.spT (.lf 19327140 19327140) (.lf 20949505 22141593))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_22 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9582172 9582172) (.lf 10406996 10970280)) (.spT (.lf 9565594 9565594) (.lf 10386709 10949994))) (.lf 15098488 15098488)) (.spT (.spC (.spT (.lf 9549090 9549090) (.lf 10366423 10935676)) (.spT (.lf 9532659 9532659) (.lf 10356299 10920491))) (.lf 15068195 15068195))) (.spC (.spT (.lf 19518180 19518180) (.lf 21120352 22331267)) (.spT (.lf 19490059 19490059) (.lf 21099766 22300390)))) (.spT (.spC (.spT (.spC (.spT (.lf 9516299 9516299) (.lf 10337300 10900475)) (.spT (.lf 9500012 9500012) (.lf 10327205 10885333))) (.lf 15038188 15038188)) (.spT (.spC (.spT (.lf 9483796 9483796) (.lf 10307113 10865548)) (.spT (.lf 9467651 9467651) (.lf 10292007 10850442))) (.lf 15008464 15008464))) (.spC (.spT (.lf 19462222 19462222) (.lf 21072667 22274613)) (.spT (.lf 19434663 19434663) (.lf 21041783 22243730))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9451576 9451576) (.lf 10276926 10834335)) (.spT (.lf 9435571 9435571) (.lf 10261864 10819273))) (.lf 14979017 14979017)) (.spT (.spC (.spT (.lf 9419636 9419636) (.lf 10251863 10803460)) (.spT (.lf 9403770 9403770) (.lf 10231820 10783417))) (.lf 14949845 14949845))) (.spC (.spT (.lf 19407379 19407379) (.lf 21021214 22214194)) (.spT (.lf 19380366 19380366) (.lf 21000686 22193665)))) (.spT (.spC (.spT (.spC (.spT (.lf 9387972 9387972) (.lf 10216881 10769653)) (.spT (.lf 9372242 9372242) (.lf 10206884 10759656))) (.lf 14920944 14920944)) (.spT (.spC (.spT (.lf 9356580 9356580) (.lf 10188549 10733976)) (.spT (.lf 9340986 9340986) (.lf 10178618 10724045))) (.lf 14892311 14892311))) (.spC (.spT (.lf 19353621 19353621) (.lf 20969963 22162052)) (.spT (.lf 19327140 19327140) (.lf 20949505 22141593)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩) (by decide +kernel) c4_B0d_sub_22_p0 c4_B0d_sub_22_p1) c4_B0d_sub_22_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩) (by decide +kernel) c4_B0d_sub_22_p3 c4_B0d_sub_22_p4) c4_B0d_sub_22_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩) (by decide +kernel) c4_B0d_sub_22_p6 c4_B0d_sub_22_p7) c4_B0d_sub_22_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩) (by decide +kernel) c4_B0d_sub_22_p9 c4_B0d_sub_22_p10) c4_B0d_sub_22_p11)))

private theorem c4_B0d_sub_23_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9325458 9325458) (.lf 10163830 10710353)) (.spT (.lf 9309996 9309996) (.lf 10144018 10690541))) (.lf 14863941 14863941)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9294601 9294601) (.lf 10134073 10676279)) (.spT (.lf 9279270 9279270) (.lf 10114299 10656505))) (.lf 14835833 14835833)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19300920 19300920) (.lf 20919028 22110136)) (.spT (.lf 19274957 19274957) (.lf 20898639 22089747))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9264006 9264006) (.lf 10100463 10646577)) (.spT (.lf 9248805 9248805) (.lf 10090599 10631781))) (.lf 14807981 14807981)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9233669 9233669) (.lf 10070956 10612440)) (.spT (.lf 9218597 9218597) (.lf 10056196 10597680))) (.lf 14780383 14780383)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19249247 19249247) (.lf 20871656 22053917)) (.spT (.lf 19223789 19223789) (.lf 20861460 22043721))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9203588 9203588) (.lf 10041442 10582917)) (.spT (.lf 9188643 9188643) (.lf 10026718 10568193))) (.lf 14753035 14753035)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9173760 9173760) (.lf 10016950 10551676)) (.spT (.lf 9158939 9158939) (.lf 10002255 10536982))) (.lf 14725935 14725935)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p8 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19198577 19198577) (.lf 20830837 22004282)) (.spT (.lf 19173610 19173610) (.lf 20810504 21983949))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p9 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9144180 9144180) (.lf 9987642 10522353)) (.spT (.lf 9129483 9129483) (.lf 9972983 10507694))) (.lf 14699079 14699079)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p10 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9114847 9114847) (.lf 9959088 10494076)) (.spT (.lf 9100271 9100271) (.lf 9944499 10479487))) (.lf 14672464 14672464)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_23_p11 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19148883 19148883) (.lf 20780035 21964953)) (.spT (.lf 19124394 19124394) (.lf 20759761 21934543))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_23 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9325458 9325458) (.lf 10163830 10710353)) (.spT (.lf 9309996 9309996) (.lf 10144018 10690541))) (.lf 14863941 14863941)) (.spT (.spC (.spT (.lf 9294601 9294601) (.lf 10134073 10676279)) (.spT (.lf 9279270 9279270) (.lf 10114299 10656505))) (.lf 14835833 14835833))) (.spC (.spT (.lf 19300920 19300920) (.lf 20919028 22110136)) (.spT (.lf 19274957 19274957) (.lf 20898639 22089747)))) (.spT (.spC (.spT (.spC (.spT (.lf 9264006 9264006) (.lf 10100463 10646577)) (.spT (.lf 9248805 9248805) (.lf 10090599 10631781))) (.lf 14807981 14807981)) (.spT (.spC (.spT (.lf 9233669 9233669) (.lf 10070956 10612440)) (.spT (.lf 9218597 9218597) (.lf 10056196 10597680))) (.lf 14780383 14780383))) (.spC (.spT (.lf 19249247 19249247) (.lf 20871656 22053917)) (.spT (.lf 19223789 19223789) (.lf 20861460 22043721))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9203588 9203588) (.lf 10041442 10582917)) (.spT (.lf 9188643 9188643) (.lf 10026718 10568193))) (.lf 14753035 14753035)) (.spT (.spC (.spT (.lf 9173760 9173760) (.lf 10016950 10551676)) (.spT (.lf 9158939 9158939) (.lf 10002255 10536982))) (.lf 14725935 14725935))) (.spC (.spT (.lf 19198577 19198577) (.lf 20830837 22004282)) (.spT (.lf 19173610 19173610) (.lf 20810504 21983949)))) (.spT (.spC (.spT (.spC (.spT (.lf 9144180 9144180) (.lf 9987642 10522353)) (.spT (.lf 9129483 9129483) (.lf 9972983 10507694))) (.lf 14699079 14699079)) (.spT (.spC (.spT (.lf 9114847 9114847) (.lf 9959088 10494076)) (.spT (.lf 9100271 9100271) (.lf 9944499 10479487))) (.lf 14672464 14672464))) (.spC (.spT (.lf 19148883 19148883) (.lf 20780035 21964953)) (.spT (.lf 19124394 19124394) (.lf 20759761 21934543)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩) (by decide +kernel) c4_B0d_sub_23_p0 c4_B0d_sub_23_p1) c4_B0d_sub_23_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩) (by decide +kernel) c4_B0d_sub_23_p3 c4_B0d_sub_23_p4) c4_B0d_sub_23_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩) (by decide +kernel) c4_B0d_sub_23_p6 c4_B0d_sub_23_p7) c4_B0d_sub_23_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩) (by decide +kernel) c4_B0d_sub_23_p9 c4_B0d_sub_23_p10) c4_B0d_sub_23_p11)))

private theorem c4_B0d_sub_24_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9085756 9085756) (.lf 9929985 10462783)) (.spT (.lf 9071301 9071301) (.lf 9920278 10448223))) (.lf 14646087 14646087)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9056905 9056905) (.lf 9906341 10433419)) (.spT (.lf 9042569 9042569) (.lf 9887012 10414090))) (.lf 14619945 14619945)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19100140 19100140) (.lf 20741221 21907229)) (.spT (.lf 19076118 19076118) (.lf 20720976 21886984))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9028291 9028291) (.lf 9878060 10407173)) (.spT (.lf 9014072 9014072) (.lf 9863597 10392710))) (.lf 14594035 14594035)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8999911 8999911) (.lf 9849181 10377487)) (.spT (.lf 8985808 8985808) (.lf 9834747 10363052))) (.lf 14568355 14568355)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19052325 19052325) (.lf 20692261 21857505)) (.spT (.lf 19028757 19028757) (.lf 20682153 21837288))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8971762 8971762) (.lf 9820940 10346441)) (.spT (.lf 8957773 8957773) (.lf 9811358 10332069))) (.lf 14542901 14542901)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8943841 8943841) (.lf 9796986 10317994)) (.spT (.lf 8929965 8929965) (.lf 9782649 10303657))) (.lf 14517670 14517670)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p8 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19005413 19005413) (.lf 20651915 21818482)) (.spT (.lf 18982289 18982289) (.lf 20631757 21788245))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p9 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8916145 8916145) (.lf 9768331 10290183)) (.spT (.lf 8902381 8902381) (.lf 9758791 10275874))) (.lf 14492660 14492660)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p10 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8888673 8888673) (.lf 9744962 10261229)) (.spT (.lf 8875019 8875019) (.lf 9730715 10246982))) (.lf 14467868 14467868)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_24_p11 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18959383 18959383) (.lf 20611599 21777495)) (.spT (.lf 18936691 18936691) (.lf 20591490 21747332))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_24 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9085756 9085756) (.lf 9929985 10462783)) (.spT (.lf 9071301 9071301) (.lf 9920278 10448223))) (.lf 14646087 14646087)) (.spT (.spC (.spT (.lf 9056905 9056905) (.lf 9906341 10433419)) (.spT (.lf 9042569 9042569) (.lf 9887012 10414090))) (.lf 14619945 14619945))) (.spC (.spT (.lf 19100140 19100140) (.lf 20741221 21907229)) (.spT (.lf 19076118 19076118) (.lf 20720976 21886984)))) (.spT (.spC (.spT (.spC (.spT (.lf 9028291 9028291) (.lf 9878060 10407173)) (.spT (.lf 9014072 9014072) (.lf 9863597 10392710))) (.lf 14594035 14594035)) (.spT (.spC (.spT (.lf 8999911 8999911) (.lf 9849181 10377487)) (.spT (.lf 8985808 8985808) (.lf 9834747 10363052))) (.lf 14568355 14568355))) (.spC (.spT (.lf 19052325 19052325) (.lf 20692261 21857505)) (.spT (.lf 19028757 19028757) (.lf 20682153 21837288))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8971762 8971762) (.lf 9820940 10346441)) (.spT (.lf 8957773 8957773) (.lf 9811358 10332069))) (.lf 14542901 14542901)) (.spT (.spC (.spT (.lf 8943841 8943841) (.lf 9796986 10317994)) (.spT (.lf 8929965 8929965) (.lf 9782649 10303657))) (.lf 14517670 14517670))) (.spC (.spT (.lf 19005413 19005413) (.lf 20651915 21818482)) (.spT (.lf 18982289 18982289) (.lf 20631757 21788245)))) (.spT (.spC (.spT (.spC (.spT (.lf 8916145 8916145) (.lf 9768331 10290183)) (.spT (.lf 8902381 8902381) (.lf 9758791 10275874))) (.lf 14492660 14492660)) (.spT (.spC (.spT (.lf 8888673 8888673) (.lf 9744962 10261229)) (.spT (.lf 8875019 8875019) (.lf 9730715 10246982))) (.lf 14467868 14467868))) (.spC (.spT (.lf 18959383 18959383) (.lf 20611599 21777495)) (.spT (.lf 18936691 18936691) (.lf 20591490 21747332)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩) (by decide +kernel) c4_B0d_sub_24_p0 c4_B0d_sub_24_p1) c4_B0d_sub_24_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩) (by decide +kernel) c4_B0d_sub_24_p3 c4_B0d_sub_24_p4) c4_B0d_sub_24_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩) (by decide +kernel) c4_B0d_sub_24_p6 c4_B0d_sub_24_p7) c4_B0d_sub_24_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩) (by decide +kernel) c4_B0d_sub_24_p9 c4_B0d_sub_24_p10) c4_B0d_sub_24_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9857790 9857790) (.lf 10666948 11244833)) (.spT (.lf 9839971 9839971) (.lf 10635909 11224140))) (.lf 15351606 15351606)) (.spT (.spC (.spT (.lf 9822233 9822233) (.lf 10630622 11212910)) (.spT (.lf 9804576 9804576) (.lf 10615141 11197428))) (.lf 15318880 15318880))) (.spC (.spT (.lf 19753795 19753795) (.lf 21339703 22571129)) (.spT (.lf 19723268 19723268) (.lf 21308474 22539900)))) (.spT (.spC (.spT (.spC (.spT (.lf 9786999 9786999) (.lf 10601231 11184685)) (.spT (.lf 9769503 9769503) (.lf 10580646 11158954))) (.lf 15286472 15286472)) (.spT (.spC (.spT (.lf 9752086 9752086) (.lf 10565137 11142617)) (.spT (.lf 9734748 9734748) (.lf 10549728 11127208))) (.lf 15254380 15254380))) (.spC (.spT (.lf 19693057 19693057) (.lf 21279356 22501561)) (.spT (.lf 19663157 19663157) (.lf 21258575 22480781))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9717489 9717489) (.lf 10532389 11105009)) (.spT (.lf 9700307 9700307) (.lf 10511898 11089641))) (.lf 15222597 15222597)) (.spT (.spC (.spT (.lf 9683203 9683203) (.lf 10499839 11070592)) (.spT (.lf 9666175 9666175) (.lf 10479312 11050064))) (.lf 15191121 15191121))) (.spC (.spT (.lf 19633565 19633565) (.lf 21229462 22450633)) (.spT (.lf 19604275 19604275) (.lf 21198365 22419535)))) (.spT (.spC (.spT (.spC (.spT (.lf 9649224 9649224) (.lf 10463984 11033821)) (.spT (.lf 9632349 9632349) (.lf 10453745 11023583))) (.lf 15159947 15159947)) (.spT (.spC (.spT (.lf 9615548 9615548) (.lf 10435201 11002463)) (.spT (.lf 9598823 9598823) (.lf 10419952 10982131))) (.lf 15129071 15129071))) (.spC (.spT (.lf 19575283 19575283) (.lf 21177668 22389681)) (.spT (.lf 19546586 19546586) (.lf 21146676 22358689)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9582172 9582172) (.lf 10406996 10970280)) (.spT (.lf 9565594 9565594) (.lf 10386709 10949994))) (.lf 15098488 15098488)) (.spT (.spC (.spT (.lf 9549090 9549090) (.lf 10366423 10935676)) (.spT (.lf 9532659 9532659) (.lf 10356299 10920491))) (.lf 15068195 15068195))) (.spC (.spT (.lf 19518180 19518180) (.lf 21120352 22331267)) (.spT (.lf 19490059 19490059) (.lf 21099766 22300390)))) (.spT (.spC (.spT (.spC (.spT (.lf 9516299 9516299) (.lf 10337300 10900475)) (.spT (.lf 9500012 9500012) (.lf 10327205 10885333))) (.lf 15038188 15038188)) (.spT (.spC (.spT (.lf 9483796 9483796) (.lf 10307113 10865548)) (.spT (.lf 9467651 9467651) (.lf 10292007 10850442))) (.lf 15008464 15008464))) (.spC (.spT (.lf 19462222 19462222) (.lf 21072667 22274613)) (.spT (.lf 19434663 19434663) (.lf 21041783 22243730))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9451576 9451576) (.lf 10276926 10834335)) (.spT (.lf 9435571 9435571) (.lf 10261864 10819273))) (.lf 14979017 14979017)) (.spT (.spC (.spT (.lf 9419636 9419636) (.lf 10251863 10803460)) (.spT (.lf 9403770 9403770) (.lf 10231820 10783417))) (.lf 14949845 14949845))) (.spC (.spT (.lf 19407379 19407379) (.lf 21021214 22214194)) (.spT (.lf 19380366 19380366) (.lf 21000686 22193665)))) (.spT (.spC (.spT (.spC (.spT (.lf 9387972 9387972) (.lf 10216881 10769653)) (.spT (.lf 9372242 9372242) (.lf 10206884 10759656))) (.lf 14920944 14920944)) (.spT (.spC (.spT (.lf 9356580 9356580) (.lf 10188549 10733976)) (.spT (.lf 9340986 9340986) (.lf 10178618 10724045))) (.lf 14892311 14892311))) (.spC (.spT (.lf 19353621 19353621) (.lf 20969963 22162052)) (.spT (.lf 19327140 19327140) (.lf 20949505 22141593)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9325458 9325458) (.lf 10163830 10710353)) (.spT (.lf 9309996 9309996) (.lf 10144018 10690541))) (.lf 14863941 14863941)) (.spT (.spC (.spT (.lf 9294601 9294601) (.lf 10134073 10676279)) (.spT (.lf 9279270 9279270) (.lf 10114299 10656505))) (.lf 14835833 14835833))) (.spC (.spT (.lf 19300920 19300920) (.lf 20919028 22110136)) (.spT (.lf 19274957 19274957) (.lf 20898639 22089747)))) (.spT (.spC (.spT (.spC (.spT (.lf 9264006 9264006) (.lf 10100463 10646577)) (.spT (.lf 9248805 9248805) (.lf 10090599 10631781))) (.lf 14807981 14807981)) (.spT (.spC (.spT (.lf 9233669 9233669) (.lf 10070956 10612440)) (.spT (.lf 9218597 9218597) (.lf 10056196 10597680))) (.lf 14780383 14780383))) (.spC (.spT (.lf 19249247 19249247) (.lf 20871656 22053917)) (.spT (.lf 19223789 19223789) (.lf 20861460 22043721))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9203588 9203588) (.lf 10041442 10582917)) (.spT (.lf 9188643 9188643) (.lf 10026718 10568193))) (.lf 14753035 14753035)) (.spT (.spC (.spT (.lf 9173760 9173760) (.lf 10016950 10551676)) (.spT (.lf 9158939 9158939) (.lf 10002255 10536982))) (.lf 14725935 14725935))) (.spC (.spT (.lf 19198577 19198577) (.lf 20830837 22004282)) (.spT (.lf 19173610 19173610) (.lf 20810504 21983949)))) (.spT (.spC (.spT (.spC (.spT (.lf 9144180 9144180) (.lf 9987642 10522353)) (.spT (.lf 9129483 9129483) (.lf 9972983 10507694))) (.lf 14699079 14699079)) (.spT (.spC (.spT (.lf 9114847 9114847) (.lf 9959088 10494076)) (.spT (.lf 9100271 9100271) (.lf 9944499 10479487))) (.lf 14672464 14672464))) (.spC (.spT (.lf 19148883 19148883) (.lf 20780035 21964953)) (.spT (.lf 19124394 19124394) (.lf 20759761 21934543)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9085756 9085756) (.lf 9929985 10462783)) (.spT (.lf 9071301 9071301) (.lf 9920278 10448223))) (.lf 14646087 14646087)) (.spT (.spC (.spT (.lf 9056905 9056905) (.lf 9906341 10433419)) (.spT (.lf 9042569 9042569) (.lf 9887012 10414090))) (.lf 14619945 14619945))) (.spC (.spT (.lf 19100140 19100140) (.lf 20741221 21907229)) (.spT (.lf 19076118 19076118) (.lf 20720976 21886984)))) (.spT (.spC (.spT (.spC (.spT (.lf 9028291 9028291) (.lf 9878060 10407173)) (.spT (.lf 9014072 9014072) (.lf 9863597 10392710))) (.lf 14594035 14594035)) (.spT (.spC (.spT (.lf 8999911 8999911) (.lf 9849181 10377487)) (.spT (.lf 8985808 8985808) (.lf 9834747 10363052))) (.lf 14568355 14568355))) (.spC (.spT (.lf 19052325 19052325) (.lf 20692261 21857505)) (.spT (.lf 19028757 19028757) (.lf 20682153 21837288))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8971762 8971762) (.lf 9820940 10346441)) (.spT (.lf 8957773 8957773) (.lf 9811358 10332069))) (.lf 14542901 14542901)) (.spT (.spC (.spT (.lf 8943841 8943841) (.lf 9796986 10317994)) (.spT (.lf 8929965 8929965) (.lf 9782649 10303657))) (.lf 14517670 14517670))) (.spC (.spT (.lf 19005413 19005413) (.lf 20651915 21818482)) (.spT (.lf 18982289 18982289) (.lf 20631757 21788245)))) (.spT (.spC (.spT (.spC (.spT (.lf 8916145 8916145) (.lf 9768331 10290183)) (.spT (.lf 8902381 8902381) (.lf 9758791 10275874))) (.lf 14492660 14492660)) (.spT (.spC (.spT (.lf 8888673 8888673) (.lf 9744962 10261229)) (.spT (.lf 8875019 8875019) (.lf 9730715 10246982))) (.lf 14467868 14467868))) (.spC (.spT (.lf 18959383 18959383) (.lf 20611599 21777495)) (.spT (.lf 18936691 18936691) (.lf 20591490 21747332)))))) = true) :=
  ⟨c4_B0d_sub_21, c4_B0d_sub_22, c4_B0d_sub_23, c4_B0d_sub_24⟩

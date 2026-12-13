-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:10:10.704832+00:00
-- url     : https://prove2.me/submissions/9a645609-2903-4ee6-b09b-27ddf2cd8a4e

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

private theorem c4_B2a_sub_19_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 9720027 11251687) (.lf 9720027 11204226)) (.lf 11849176 13658551)) (.spT (.lf 9696377 11130600) (.lf 11820346 13623955))) (.lf 20351360 23457354)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 9677444 11110179) (.lf 9677444 11110179)) (.lf 11797265 13598664)) (.spT (.spC (.lf 9658579 11086284) (.spT (.lf 9244333 9244333) (.lf 9639715 11105148))) (.lf 11774268 13569918))) (.lf 20291824 23380300)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p2 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9229883 9229883) (.lf 9630347 11094228)) (.spT (.lf 9215492 9215492) (.lf 9620933 11075400))) (.lf 11751328 13535368)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p3 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9201159 9201159) (.lf 9602161 11059671)) (.spT (.lf 9186884 9186884) (.lf 9588081 11045591))) (.lf 11716933 13512439)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p4 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20232530 23311351) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p5 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9172666 9172666) (.lf 9578729 11027424)) (.spT (.lf 9158506 9158506) (.lf 9564671 11013366))) (.lf 11699778 13481288)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p6 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9144403 9144403) (.lf 9551754 10997564)) (.spT (.lf 9130357 9130357) (.lf 9542435 10983586))) (.lf 11688342 13458414)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p7 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20183158 23307145) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p8 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9116367 9116367) (.lf 9528561 10967524)) (.spT (.lf 9102432 9102432) (.lf 9514623 10953586))) (.lf 11654275 13421202)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p9 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9088554 9088554) (.lf 9505277 10939180)) (.spT (.lf 9074730 9074730) (.lf 9491367 10925270))) (.lf 11631469 13392693)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p10 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20186445 23246323) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p11 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9060961 9060961) (.lf 9477881 10908804)) (.spT (.lf 9047247 9047247) (.lf 9468626 10894920))) (.lf 11609271 13362262)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p12 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9033588 9033588) (.lf 9454787 10881878)) (.spT (.lf 9019982 9019982) (.lf 9445554 10863411))) (.lf 11580983 13333975)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p13 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20137210 23242021) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p14 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9006429 9006429) (.lf 9427018 10851447)) (.spT (.lf 8992930 8992930) (.lf 9417803 10837624))) (.lf 11558257 13303340)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p15 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8979484 8979484) (.lf 9408713 10820893)) (.spT (.lf 8966091 8966091) (.lf 9390319 10802499))) (.lf 11535814 13280896)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p16 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20140013 23165565) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p17 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8952750 8952750) (.lf 9381581 10792260)) (.spT (.lf 8939461 8939461) (.lf 9372420 10778517))) (.lf 11518872 13257856)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p18 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8926224 8926224) (.lf 9359137 10768008)) (.spT (.lf 8913038 8913038) (.lf 9345454 10749765))) (.lf 11496484 13224273)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_19_p19 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20090891 23107221) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_19 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 9720027 11251687) (.lf 9720027 11204226)) (.lf 11849176 13658551)) (.spT (.lf 9696377 11130600) (.lf 11820346 13623955))) (.lf 20351360 23457354)) (.spT (.spC (.spT (.spC (.lf 9677444 11110179) (.lf 9677444 11110179)) (.lf 11797265 13598664)) (.spT (.spC (.lf 9658579 11086284) (.spT (.lf 9244333 9244333) (.lf 9639715 11105148))) (.lf 11774268 13569918))) (.lf 20291824 23380300))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9229883 9229883) (.lf 9630347 11094228)) (.spT (.lf 9215492 9215492) (.lf 9620933 11075400))) (.lf 11751328 13535368)) (.spT (.spC (.spT (.lf 9201159 9201159) (.lf 9602161 11059671)) (.spT (.lf 9186884 9186884) (.lf 9588081 11045591))) (.lf 11716933 13512439))) (.lf 20232530 23311351)) (.spT (.spC (.spT (.spC (.spT (.lf 9172666 9172666) (.lf 9578729 11027424)) (.spT (.lf 9158506 9158506) (.lf 9564671 11013366))) (.lf 11699778 13481288)) (.spT (.spC (.spT (.lf 9144403 9144403) (.lf 9551754 10997564)) (.spT (.lf 9130357 9130357) (.lf 9542435 10983586))) (.lf 11688342 13458414))) (.lf 20183158 23307145)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9116367 9116367) (.lf 9528561 10967524)) (.spT (.lf 9102432 9102432) (.lf 9514623 10953586))) (.lf 11654275 13421202)) (.spT (.spC (.spT (.lf 9088554 9088554) (.lf 9505277 10939180)) (.spT (.lf 9074730 9074730) (.lf 9491367 10925270))) (.lf 11631469 13392693))) (.lf 20186445 23246323)) (.spT (.spC (.spT (.spC (.spT (.lf 9060961 9060961) (.lf 9477881 10908804)) (.spT (.lf 9047247 9047247) (.lf 9468626 10894920))) (.lf 11609271 13362262)) (.spT (.spC (.spT (.lf 9033588 9033588) (.lf 9454787 10881878)) (.spT (.lf 9019982 9019982) (.lf 9445554 10863411))) (.lf 11580983 13333975))) (.lf 20137210 23242021))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9006429 9006429) (.lf 9427018 10851447)) (.spT (.lf 8992930 8992930) (.lf 9417803 10837624))) (.lf 11558257 13303340)) (.spT (.spC (.spT (.lf 8979484 8979484) (.lf 9408713 10820893)) (.spT (.lf 8966091 8966091) (.lf 9390319 10802499))) (.lf 11535814 13280896))) (.lf 20140013 23165565)) (.spT (.spC (.spT (.spC (.spT (.lf 8952750 8952750) (.lf 9381581 10792260)) (.spT (.lf 8939461 8939461) (.lf 9372420 10778517))) (.lf 11518872 13257856)) (.spT (.spC (.spT (.lf 8926224 8926224) (.lf 9359137 10768008)) (.spT (.lf 8913038 8913038) (.lf 9345454 10749765))) (.lf 11496484 13224273))) (.lf 20090891 23107221))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B2a_sub_19_p0 c4_B2a_sub_19_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩) (by decide +kernel) c4_B2a_sub_19_p2 c4_B2a_sub_19_p3) c4_B2a_sub_19_p4) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩) (by decide +kernel) c4_B2a_sub_19_p5 c4_B2a_sub_19_p6) c4_B2a_sub_19_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩) (by decide +kernel) c4_B2a_sub_19_p8 c4_B2a_sub_19_p9) c4_B2a_sub_19_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩) (by decide +kernel) c4_B2a_sub_19_p11 c4_B2a_sub_19_p12) c4_B2a_sub_19_p13)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩) (by decide +kernel) c4_B2a_sub_19_p14 c4_B2a_sub_19_p15) c4_B2a_sub_19_p16) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩) (by decide +kernel) c4_B2a_sub_19_p17 c4_B2a_sub_19_p18) c4_B2a_sub_19_p19))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 9720027 11251687) (.lf 9720027 11204226)) (.lf 11849176 13658551)) (.spT (.lf 9696377 11130600) (.lf 11820346 13623955))) (.lf 20351360 23457354)) (.spT (.spC (.spT (.spC (.lf 9677444 11110179) (.lf 9677444 11110179)) (.lf 11797265 13598664)) (.spT (.spC (.lf 9658579 11086284) (.spT (.lf 9244333 9244333) (.lf 9639715 11105148))) (.lf 11774268 13569918))) (.lf 20291824 23380300))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9229883 9229883) (.lf 9630347 11094228)) (.spT (.lf 9215492 9215492) (.lf 9620933 11075400))) (.lf 11751328 13535368)) (.spT (.spC (.spT (.lf 9201159 9201159) (.lf 9602161 11059671)) (.spT (.lf 9186884 9186884) (.lf 9588081 11045591))) (.lf 11716933 13512439))) (.lf 20232530 23311351)) (.spT (.spC (.spT (.spC (.spT (.lf 9172666 9172666) (.lf 9578729 11027424)) (.spT (.lf 9158506 9158506) (.lf 9564671 11013366))) (.lf 11699778 13481288)) (.spT (.spC (.spT (.lf 9144403 9144403) (.lf 9551754 10997564)) (.spT (.lf 9130357 9130357) (.lf 9542435 10983586))) (.lf 11688342 13458414))) (.lf 20183158 23307145)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9116367 9116367) (.lf 9528561 10967524)) (.spT (.lf 9102432 9102432) (.lf 9514623 10953586))) (.lf 11654275 13421202)) (.spT (.spC (.spT (.lf 9088554 9088554) (.lf 9505277 10939180)) (.spT (.lf 9074730 9074730) (.lf 9491367 10925270))) (.lf 11631469 13392693))) (.lf 20186445 23246323)) (.spT (.spC (.spT (.spC (.spT (.lf 9060961 9060961) (.lf 9477881 10908804)) (.spT (.lf 9047247 9047247) (.lf 9468626 10894920))) (.lf 11609271 13362262)) (.spT (.spC (.spT (.lf 9033588 9033588) (.lf 9454787 10881878)) (.spT (.lf 9019982 9019982) (.lf 9445554 10863411))) (.lf 11580983 13333975))) (.lf 20137210 23242021))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9006429 9006429) (.lf 9427018 10851447)) (.spT (.lf 8992930 8992930) (.lf 9417803 10837624))) (.lf 11558257 13303340)) (.spT (.spC (.spT (.lf 8979484 8979484) (.lf 9408713 10820893)) (.spT (.lf 8966091 8966091) (.lf 9390319 10802499))) (.lf 11535814 13280896))) (.lf 20140013 23165565)) (.spT (.spC (.spT (.spC (.spT (.lf 8952750 8952750) (.lf 9381581 10792260)) (.spT (.lf 8939461 8939461) (.lf 9372420 10778517))) (.lf 11518872 13257856)) (.spT (.spC (.spT (.lf 8926224 8926224) (.lf 9359137 10768008)) (.spT (.lf 8913038 8913038) (.lf 9345454 10749765))) (.lf 11496484 13224273))) (.lf 20090891 23107221))))) = true) :=
  c4_B2a_sub_19

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:43.86674+00:00
-- url     : https://prove2.me/submissions/a382b766-be36-4c7c-b43f-baaf2e65ebaa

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_109_p0 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18209154 18209154) (.lf 19816445 20495777)) (.spT (.lf 18202171 18202171) (.lf 19816445 20476377))) (.lf 30785720 31791560)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p1 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18195305 18195305) (.lf 19806745 20468397)) (.spT (.lf 18188555 18188555) (.lf 19806745 20448997))) (.lf 30736305 31754480)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p2 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18181921 18181921) (.lf 19806754 20443723)) (.spT (.lf 18175404 18175404) (.lf 19806754 20424323))) (.lf 30736320 31729811)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p3 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18169002 18169002) (.lf 19797088 20409438)) (.spT (.lf 18162716 18162716) (.lf 19816478 20409438))) (.lf 30721319 31690019)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p4 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18156545 18156545) (.lf 19797088 20384742)) (.spT (.lf 18150489 18150489) (.lf 19797088 20384742))) (.lf 30721319 31665323)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p5 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18144548 18144548) (.lf 19804709 20367089)) (.spT (.lf 18138721 18138721) (.lf 19795062 20347795))) (.lf 30721319 31628280)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p6 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18133009 18133009) (.lf 19804709 20342393)) (.spT (.lf 18127410 18127410) (.lf 19795062 20323100))) (.lf 30721319 31603584)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p7 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18121925 18121925) (.lf 19806802 20327480)) (.spT (.lf 18116553 18116553) (.lf 19797112 20308099))) (.lf 30805053 31563791)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p8 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18111295 18111295) (.lf 19804662 20302657)) (.spT (.lf 18106150 18106150) (.lf 19804662 20283373))) (.lf 30805023 31539054)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p9 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18101117 18101117) (.lf 19804662 20277961)) (.spT (.lf 18096197 18096197) (.lf 19795020 20268319))) (.lf 30805023 31514359)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p10 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18091389 18091389) (.lf 19804671 20260253)) (.spT (.lf 18086694 18086694) (.lf 19804671 20240969))) (.lf 30805038 31477372)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p11 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18082110 18082110) (.lf 19804671 20235570)) (.spT (.lf 18077639 18077639) (.lf 19804671 20216286))) (.lf 30805038 31452689)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p12 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18073278 18073278) (.lf 19796196 20211956)) (.spT (.lf 18069029 18069029) (.lf 19796196 20202290))) (.lf 30805053 31427948)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p13 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18064892 18064892) (.lf 19796196 20187273)) (.spT (.lf 18060865 18060865) (.lf 19796196 20177607))) (.lf 30755685 31353897)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p14 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18056949 18056949) (.lf 19796191 20169538)) (.spT (.lf 18053144 18053144) (.lf 19796191 20159867))) (.lf 30770703 31331943)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_109_p15 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18049449 18049449) (.lf 19805862 20154513)) (.spT (.lf 18045865 18045865) (.lf 19805862 20144842))) (.lf 30770703 31307248)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_109 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18209154 18209154) (.lf 19816445 20495777)) (.spT (.lf 18202171 18202171) (.lf 19816445 20476377))) (.lf 30785720 31791560)) (.spT (.spC (.spT (.lf 18195305 18195305) (.lf 19806745 20468397)) (.spT (.lf 18188555 18188555) (.lf 19806745 20448997))) (.lf 30736305 31754480))) (.spC (.spT (.spC (.spT (.lf 18181921 18181921) (.lf 19806754 20443723)) (.spT (.lf 18175404 18175404) (.lf 19806754 20424323))) (.lf 30736320 31729811)) (.spT (.spC (.spT (.lf 18169002 18169002) (.lf 19797088 20409438)) (.spT (.lf 18162716 18162716) (.lf 19816478 20409438))) (.lf 30721319 31690019)))) (.spC (.spC (.spT (.spC (.spT (.lf 18156545 18156545) (.lf 19797088 20384742)) (.spT (.lf 18150489 18150489) (.lf 19797088 20384742))) (.lf 30721319 31665323)) (.spT (.spC (.spT (.lf 18144548 18144548) (.lf 19804709 20367089)) (.spT (.lf 18138721 18138721) (.lf 19795062 20347795))) (.lf 30721319 31628280))) (.spC (.spT (.spC (.spT (.lf 18133009 18133009) (.lf 19804709 20342393)) (.spT (.lf 18127410 18127410) (.lf 19795062 20323100))) (.lf 30721319 31603584)) (.spT (.spC (.spT (.lf 18121925 18121925) (.lf 19806802 20327480)) (.spT (.lf 18116553 18116553) (.lf 19797112 20308099))) (.lf 30805053 31563791))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18111295 18111295) (.lf 19804662 20302657)) (.spT (.lf 18106150 18106150) (.lf 19804662 20283373))) (.lf 30805023 31539054)) (.spT (.spC (.spT (.lf 18101117 18101117) (.lf 19804662 20277961)) (.spT (.lf 18096197 18096197) (.lf 19795020 20268319))) (.lf 30805023 31514359))) (.spC (.spT (.spC (.spT (.lf 18091389 18091389) (.lf 19804671 20260253)) (.spT (.lf 18086694 18086694) (.lf 19804671 20240969))) (.lf 30805038 31477372)) (.spT (.spC (.spT (.lf 18082110 18082110) (.lf 19804671 20235570)) (.spT (.lf 18077639 18077639) (.lf 19804671 20216286))) (.lf 30805038 31452689)))) (.spC (.spC (.spT (.spC (.spT (.lf 18073278 18073278) (.lf 19796196 20211956)) (.spT (.lf 18069029 18069029) (.lf 19796196 20202290))) (.lf 30805053 31427948)) (.spT (.spC (.spT (.lf 18064892 18064892) (.lf 19796196 20187273)) (.spT (.lf 18060865 18060865) (.lf 19796196 20177607))) (.lf 30755685 31353897))) (.spC (.spT (.spC (.spT (.lf 18056949 18056949) (.lf 19796191 20169538)) (.spT (.lf 18053144 18053144) (.lf 19796191 20159867))) (.lf 30770703 31331943)) (.spT (.spC (.spT (.lf 18049449 18049449) (.lf 19805862 20154513)) (.spT (.lf 18045865 18045865) (.lf 19805862 20144842))) (.lf 30770703 31307248)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B5_sub_109_p0 c4_B5_sub_109_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B5_sub_109_p2 c4_B5_sub_109_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B5_sub_109_p4 c4_B5_sub_109_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B5_sub_109_p6 c4_B5_sub_109_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B5_sub_109_p8 c4_B5_sub_109_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B5_sub_109_p10 c4_B5_sub_109_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B5_sub_109_p12 c4_B5_sub_109_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B5_sub_109_p14 c4_B5_sub_109_p15))))

private theorem c4_B5_sub_110_p0 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18042391 18042391) (.lf 19805824 20139263)) (.spT (.lf 18039027 18039027) (.lf 19805824 20129592))) (.lf 30770644 31282306)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p1 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18035772 18035772) (.lf 19805819 20114524)) (.spT (.lf 18032628 18032628) (.lf 19805819 20104849))) (.lf 30785669 31272683)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p2 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18029593 18029593) (.lf 19815499 20099491)) (.spT (.lf 18026668 18026668) (.lf 19815499 20089815))) (.lf 30785676 31247977)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p3 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18023852 18023852) (.lf 19815499 20084459)) (.spT (.lf 18021146 18021146) (.lf 19815499 20074783))) (.lf 30785676 31173854)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p4 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18018548 18018548) (.lf 19825170 20067825)) (.spT (.lf 18016060 18016060) (.lf 19825170 20058144))) (.lf 30800701 31151914)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p5 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18013680 18013680) (.lf 19825170 20045784)) (.spT (.lf 18011410 18011410) (.lf 19825170 20045784))) (.lf 30800701 31139554)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p6 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18009248 18009248) (.lf 19834851 20037728)) (.spT (.lf 18007195 18007195) (.lf 19834851 20028043))) (.lf 30815740 31117544)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p7 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18005250 18005250) (.lf 19834846 20022657)) (.spT (.lf 18003414 18003414) (.lf 19844535 20012967))) (.lf 30830787 31107884)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p8 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18001686 18001686) (.lf 19844536 20007584)) (.spT (.lf 18000067 18000067) (.lf 19844536 19997895))) (.lf 30830787 31083122)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p9 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17998556 17998556) (.lf 19854230 19992503)) (.spT (.lf 17997153 17997153) (.lf 19854230 19982809))) (.lf 30845849 31073451)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p10 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17995858 17995858) (.lf 19854230 19974730)) (.spT (.lf 17994671 17994671) (.lf 19863929 19974730))) (.lf 30860917 31051392)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p11 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17993593 17993593) (.lf 19863924 19959647)) (.spT (.lf 17992622 17992622) (.lf 19873628 19959647))) (.lf 30875986 31041717)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p12 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17991759 17991759) (.lf 19873633 19955279)) (.spT (.lf 17991004 17991004) (.lf 19883342 19945570))) (.lf 30891077 30982432)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p13 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17990357 17990357) (.lf 19883342 19940195)) (.spT (.lf 17989818 17989818) (.lf 19883342 19930487))) (.lf 30891077 30957639)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p14 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17989387 17989387) (.lf 19893050 19925095)) (.spT (.lf 17989064 17989064) (.lf 19893050 19925095))) (.lf 30906161 30947919)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_110_p15 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17988848 17988848) (.lf 19902769 19919710)) (.spT (.lf 17988740 17988740) (.lf 19902769 19909992))) (.lf 30921259 30938200)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_110 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18042391 18042391) (.lf 19805824 20139263)) (.spT (.lf 18039027 18039027) (.lf 19805824 20129592))) (.lf 30770644 31282306)) (.spT (.spC (.spT (.lf 18035772 18035772) (.lf 19805819 20114524)) (.spT (.lf 18032628 18032628) (.lf 19805819 20104849))) (.lf 30785669 31272683))) (.spC (.spT (.spC (.spT (.lf 18029593 18029593) (.lf 19815499 20099491)) (.spT (.lf 18026668 18026668) (.lf 19815499 20089815))) (.lf 30785676 31247977)) (.spT (.spC (.spT (.lf 18023852 18023852) (.lf 19815499 20084459)) (.spT (.lf 18021146 18021146) (.lf 19815499 20074783))) (.lf 30785676 31173854)))) (.spC (.spC (.spT (.spC (.spT (.lf 18018548 18018548) (.lf 19825170 20067825)) (.spT (.lf 18016060 18016060) (.lf 19825170 20058144))) (.lf 30800701 31151914)) (.spT (.spC (.spT (.lf 18013680 18013680) (.lf 19825170 20045784)) (.spT (.lf 18011410 18011410) (.lf 19825170 20045784))) (.lf 30800701 31139554))) (.spC (.spT (.spC (.spT (.lf 18009248 18009248) (.lf 19834851 20037728)) (.spT (.lf 18007195 18007195) (.lf 19834851 20028043))) (.lf 30815740 31117544)) (.spT (.spC (.spT (.lf 18005250 18005250) (.lf 19834846 20022657)) (.spT (.lf 18003414 18003414) (.lf 19844535 20012967))) (.lf 30830787 31107884))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18001686 18001686) (.lf 19844536 20007584)) (.spT (.lf 18000067 18000067) (.lf 19844536 19997895))) (.lf 30830787 31083122)) (.spT (.spC (.spT (.lf 17998556 17998556) (.lf 19854230 19992503)) (.spT (.lf 17997153 17997153) (.lf 19854230 19982809))) (.lf 30845849 31073451))) (.spC (.spT (.spC (.spT (.lf 17995858 17995858) (.lf 19854230 19974730)) (.spT (.lf 17994671 17994671) (.lf 19863929 19974730))) (.lf 30860917 31051392)) (.spT (.spC (.spT (.lf 17993593 17993593) (.lf 19863924 19959647)) (.spT (.lf 17992622 17992622) (.lf 19873628 19959647))) (.lf 30875986 31041717)))) (.spC (.spC (.spT (.spC (.spT (.lf 17991759 17991759) (.lf 19873633 19955279)) (.spT (.lf 17991004 17991004) (.lf 19883342 19945570))) (.lf 30891077 30982432)) (.spT (.spC (.spT (.lf 17990357 17990357) (.lf 19883342 19940195)) (.spT (.lf 17989818 17989818) (.lf 19883342 19930487))) (.lf 30891077 30957639))) (.spC (.spT (.spC (.spT (.lf 17989387 17989387) (.lf 19893050 19925095)) (.spT (.lf 17989064 17989064) (.lf 19893050 19925095))) (.lf 30906161 30947919)) (.spT (.spC (.spT (.lf 17988848 17988848) (.lf 19902769 19919710)) (.spT (.lf 17988740 17988740) (.lf 19902769 19909992))) (.lf 30921259 30938200)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B5_sub_110_p0 c4_B5_sub_110_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B5_sub_110_p2 c4_B5_sub_110_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B5_sub_110_p4 c4_B5_sub_110_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B5_sub_110_p6 c4_B5_sub_110_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B5_sub_110_p8 c4_B5_sub_110_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B5_sub_110_p10 c4_B5_sub_110_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B5_sub_110_p12 c4_B5_sub_110_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B5_sub_110_p14 c4_B5_sub_110_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18209154 18209154) (.lf 19816445 20495777)) (.spT (.lf 18202171 18202171) (.lf 19816445 20476377))) (.lf 30785720 31791560)) (.spT (.spC (.spT (.lf 18195305 18195305) (.lf 19806745 20468397)) (.spT (.lf 18188555 18188555) (.lf 19806745 20448997))) (.lf 30736305 31754480))) (.spC (.spT (.spC (.spT (.lf 18181921 18181921) (.lf 19806754 20443723)) (.spT (.lf 18175404 18175404) (.lf 19806754 20424323))) (.lf 30736320 31729811)) (.spT (.spC (.spT (.lf 18169002 18169002) (.lf 19797088 20409438)) (.spT (.lf 18162716 18162716) (.lf 19816478 20409438))) (.lf 30721319 31690019)))) (.spC (.spC (.spT (.spC (.spT (.lf 18156545 18156545) (.lf 19797088 20384742)) (.spT (.lf 18150489 18150489) (.lf 19797088 20384742))) (.lf 30721319 31665323)) (.spT (.spC (.spT (.lf 18144548 18144548) (.lf 19804709 20367089)) (.spT (.lf 18138721 18138721) (.lf 19795062 20347795))) (.lf 30721319 31628280))) (.spC (.spT (.spC (.spT (.lf 18133009 18133009) (.lf 19804709 20342393)) (.spT (.lf 18127410 18127410) (.lf 19795062 20323100))) (.lf 30721319 31603584)) (.spT (.spC (.spT (.lf 18121925 18121925) (.lf 19806802 20327480)) (.spT (.lf 18116553 18116553) (.lf 19797112 20308099))) (.lf 30805053 31563791))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18111295 18111295) (.lf 19804662 20302657)) (.spT (.lf 18106150 18106150) (.lf 19804662 20283373))) (.lf 30805023 31539054)) (.spT (.spC (.spT (.lf 18101117 18101117) (.lf 19804662 20277961)) (.spT (.lf 18096197 18096197) (.lf 19795020 20268319))) (.lf 30805023 31514359))) (.spC (.spT (.spC (.spT (.lf 18091389 18091389) (.lf 19804671 20260253)) (.spT (.lf 18086694 18086694) (.lf 19804671 20240969))) (.lf 30805038 31477372)) (.spT (.spC (.spT (.lf 18082110 18082110) (.lf 19804671 20235570)) (.spT (.lf 18077639 18077639) (.lf 19804671 20216286))) (.lf 30805038 31452689)))) (.spC (.spC (.spT (.spC (.spT (.lf 18073278 18073278) (.lf 19796196 20211956)) (.spT (.lf 18069029 18069029) (.lf 19796196 20202290))) (.lf 30805053 31427948)) (.spT (.spC (.spT (.lf 18064892 18064892) (.lf 19796196 20187273)) (.spT (.lf 18060865 18060865) (.lf 19796196 20177607))) (.lf 30755685 31353897))) (.spC (.spT (.spC (.spT (.lf 18056949 18056949) (.lf 19796191 20169538)) (.spT (.lf 18053144 18053144) (.lf 19796191 20159867))) (.lf 30770703 31331943)) (.spT (.spC (.spT (.lf 18049449 18049449) (.lf 19805862 20154513)) (.spT (.lf 18045865 18045865) (.lf 19805862 20144842))) (.lf 30770703 31307248)))))) = true) ∧
    (evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18042391 18042391) (.lf 19805824 20139263)) (.spT (.lf 18039027 18039027) (.lf 19805824 20129592))) (.lf 30770644 31282306)) (.spT (.spC (.spT (.lf 18035772 18035772) (.lf 19805819 20114524)) (.spT (.lf 18032628 18032628) (.lf 19805819 20104849))) (.lf 30785669 31272683))) (.spC (.spT (.spC (.spT (.lf 18029593 18029593) (.lf 19815499 20099491)) (.spT (.lf 18026668 18026668) (.lf 19815499 20089815))) (.lf 30785676 31247977)) (.spT (.spC (.spT (.lf 18023852 18023852) (.lf 19815499 20084459)) (.spT (.lf 18021146 18021146) (.lf 19815499 20074783))) (.lf 30785676 31173854)))) (.spC (.spC (.spT (.spC (.spT (.lf 18018548 18018548) (.lf 19825170 20067825)) (.spT (.lf 18016060 18016060) (.lf 19825170 20058144))) (.lf 30800701 31151914)) (.spT (.spC (.spT (.lf 18013680 18013680) (.lf 19825170 20045784)) (.spT (.lf 18011410 18011410) (.lf 19825170 20045784))) (.lf 30800701 31139554))) (.spC (.spT (.spC (.spT (.lf 18009248 18009248) (.lf 19834851 20037728)) (.spT (.lf 18007195 18007195) (.lf 19834851 20028043))) (.lf 30815740 31117544)) (.spT (.spC (.spT (.lf 18005250 18005250) (.lf 19834846 20022657)) (.spT (.lf 18003414 18003414) (.lf 19844535 20012967))) (.lf 30830787 31107884))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18001686 18001686) (.lf 19844536 20007584)) (.spT (.lf 18000067 18000067) (.lf 19844536 19997895))) (.lf 30830787 31083122)) (.spT (.spC (.spT (.lf 17998556 17998556) (.lf 19854230 19992503)) (.spT (.lf 17997153 17997153) (.lf 19854230 19982809))) (.lf 30845849 31073451))) (.spC (.spT (.spC (.spT (.lf 17995858 17995858) (.lf 19854230 19974730)) (.spT (.lf 17994671 17994671) (.lf 19863929 19974730))) (.lf 30860917 31051392)) (.spT (.spC (.spT (.lf 17993593 17993593) (.lf 19863924 19959647)) (.spT (.lf 17992622 17992622) (.lf 19873628 19959647))) (.lf 30875986 31041717)))) (.spC (.spC (.spT (.spC (.spT (.lf 17991759 17991759) (.lf 19873633 19955279)) (.spT (.lf 17991004 17991004) (.lf 19883342 19945570))) (.lf 30891077 30982432)) (.spT (.spC (.spT (.lf 17990357 17990357) (.lf 19883342 19940195)) (.spT (.lf 17989818 17989818) (.lf 19883342 19930487))) (.lf 30891077 30957639))) (.spC (.spT (.spC (.spT (.lf 17989387 17989387) (.lf 19893050 19925095)) (.spT (.lf 17989064 17989064) (.lf 19893050 19925095))) (.lf 30906161 30947919)) (.spT (.spC (.spT (.lf 17988848 17988848) (.lf 19902769 19919710)) (.spT (.lf 17988740 17988740) (.lf 19902769 19909992))) (.lf 30921259 30938200)))))) = true) :=
  ⟨c4_B5_sub_109, c4_B5_sub_110⟩

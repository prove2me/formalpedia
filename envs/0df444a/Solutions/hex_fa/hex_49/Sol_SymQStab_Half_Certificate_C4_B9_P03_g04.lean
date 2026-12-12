-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:39:01.644825+00:00
-- url     : https://prove2.me/submissions/37316d28-1295-4237-9827-bbb2a20006e8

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_105_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40662336 45343811) (.lf 45958313 51268125)) (.spT (.lf 40642491 45234555) (.lf 45935883 51155977))) (.spC (.spT (.lf 40602801 45105694) (.lf 45891024 51021334)) (.spT (.lf 40513170 44993655) (.lf 45891024 50909295)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_105_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40563227 44865280) (.lf 45846296 50775154)) (.spT (.lf 40434158 44736736) (.lf 45801524 50640839))) (.spC (.spT (.lf 40434158 44624938) (.lf 45801524 50529041)) (.spT (.lf 40394710 44518987) (.lf 45756840 50417329)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_105_p2 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40464331 44499455) (.lf 45734519 50305596)) (.spT (.lf 40444582 44390687) (.lf 45712199 50193994))) (.spC (.spT (.lf 40405086 44262388) (.lf 45667558 50060028)) (.spT (.lf 40315891 44173194) (.lf 45667558 49970833)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_105_p3 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40296225 44064529) (.lf 45645281 49859340)) (.spT (.lf 40296225 43953090) (.lf 45645281 49747901))) (.spC (.spT (.lf 40276559 43844567) (.lf 45623004 49636550)) (.spT (.lf 40256892 43758287) (.lf 45600728 49547442)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_105_p4 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40326553 43740224) (.lf 45578798 49437574)) (.spT (.lf 40326553 43651203) (.lf 45578798 49348553))) (.spC (.spT (.lf 40306843 43542646) (.lf 45556521 49237211)) (.spT (.lf 40306843 43453712) (.lf 45556521 49148277)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_105_p5 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40287210 43345448) (.lf 45534330 49037240)) (.spT (.lf 40287210 43256514) (.lf 45534330 48948306))) (.spC (.spT (.lf 40267539 43170337) (.lf 45512097 48859350)) (.spT (.lf 40267539 43081447) (.lf 45512097 48770459)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_105_p6 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40223113 43037389) (.lf 45512119 48681958)) (.spT (.lf 40267558 42992944) (.lf 45512119 48593067))) (.spC (.spT (.lf 40267548 42904032) (.lf 45512108 48504155)) (.spT (.lf 40247896 42817918) (.lf 45489896 48415307)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_105_p7 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40247906 42729112) (.lf 45489907 48326503)) (.spT (.lf 40247906 42640265) (.lf 45489907 48237656))) (.spC (.spT (.lf 40247906 42573629) (.lf 45489907 48171020)) (.spT (.lf 40247906 42484782) (.lf 45489907 48082173)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_105 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40662336 45343811) (.lf 45958313 51268125)) (.spT (.lf 40642491 45234555) (.lf 45935883 51155977))) (.spC (.spT (.lf 40602801 45105694) (.lf 45891024 51021334)) (.spT (.lf 40513170 44993655) (.lf 45891024 50909295)))) (.spC (.spC (.spT (.lf 40563227 44865280) (.lf 45846296 50775154)) (.spT (.lf 40434158 44736736) (.lf 45801524 50640839))) (.spC (.spT (.lf 40434158 44624938) (.lf 45801524 50529041)) (.spT (.lf 40394710 44518987) (.lf 45756840 50417329))))) (.spC (.spC (.spC (.spT (.lf 40464331 44499455) (.lf 45734519 50305596)) (.spT (.lf 40444582 44390687) (.lf 45712199 50193994))) (.spC (.spT (.lf 40405086 44262388) (.lf 45667558 50060028)) (.spT (.lf 40315891 44173194) (.lf 45667558 49970833)))) (.spC (.spC (.spT (.lf 40296225 44064529) (.lf 45645281 49859340)) (.spT (.lf 40296225 43953090) (.lf 45645281 49747901))) (.spC (.spT (.lf 40276559 43844567) (.lf 45623004 49636550)) (.spT (.lf 40256892 43758287) (.lf 45600728 49547442)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40326553 43740224) (.lf 45578798 49437574)) (.spT (.lf 40326553 43651203) (.lf 45578798 49348553))) (.spC (.spT (.lf 40306843 43542646) (.lf 45556521 49237211)) (.spT (.lf 40306843 43453712) (.lf 45556521 49148277)))) (.spC (.spC (.spT (.lf 40287210 43345448) (.lf 45534330 49037240)) (.spT (.lf 40287210 43256514) (.lf 45534330 48948306))) (.spC (.spT (.lf 40267539 43170337) (.lf 45512097 48859350)) (.spT (.lf 40267539 43081447) (.lf 45512097 48770459))))) (.spC (.spC (.spC (.spT (.lf 40223113 43037389) (.lf 45512119 48681958)) (.spT (.lf 40267558 42992944) (.lf 45512119 48593067))) (.spC (.spT (.lf 40267548 42904032) (.lf 45512108 48504155)) (.spT (.lf 40247896 42817918) (.lf 45489896 48415307)))) (.spC (.spC (.spT (.lf 40247906 42729112) (.lf 45489907 48326503)) (.spT (.lf 40247906 42640265) (.lf 45489907 48237656))) (.spC (.spT (.lf 40247906 42573629) (.lf 45489907 48171020)) (.spT (.lf 40247906 42484782) (.lf 45489907 48082173))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B9_sub_105_p0 c4_B9_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B9_sub_105_p2 c4_B9_sub_105_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B9_sub_105_p4 c4_B9_sub_105_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B9_sub_105_p6 c4_B9_sub_105_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40662336 45343811) (.lf 45958313 51268125)) (.spT (.lf 40642491 45234555) (.lf 45935883 51155977))) (.spC (.spT (.lf 40602801 45105694) (.lf 45891024 51021334)) (.spT (.lf 40513170 44993655) (.lf 45891024 50909295)))) (.spC (.spC (.spT (.lf 40563227 44865280) (.lf 45846296 50775154)) (.spT (.lf 40434158 44736736) (.lf 45801524 50640839))) (.spC (.spT (.lf 40434158 44624938) (.lf 45801524 50529041)) (.spT (.lf 40394710 44518987) (.lf 45756840 50417329))))) (.spC (.spC (.spC (.spT (.lf 40464331 44499455) (.lf 45734519 50305596)) (.spT (.lf 40444582 44390687) (.lf 45712199 50193994))) (.spC (.spT (.lf 40405086 44262388) (.lf 45667558 50060028)) (.spT (.lf 40315891 44173194) (.lf 45667558 49970833)))) (.spC (.spC (.spT (.lf 40296225 44064529) (.lf 45645281 49859340)) (.spT (.lf 40296225 43953090) (.lf 45645281 49747901))) (.spC (.spT (.lf 40276559 43844567) (.lf 45623004 49636550)) (.spT (.lf 40256892 43758287) (.lf 45600728 49547442)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40326553 43740224) (.lf 45578798 49437574)) (.spT (.lf 40326553 43651203) (.lf 45578798 49348553))) (.spC (.spT (.lf 40306843 43542646) (.lf 45556521 49237211)) (.spT (.lf 40306843 43453712) (.lf 45556521 49148277)))) (.spC (.spC (.spT (.lf 40287210 43345448) (.lf 45534330 49037240)) (.spT (.lf 40287210 43256514) (.lf 45534330 48948306))) (.spC (.spT (.lf 40267539 43170337) (.lf 45512097 48859350)) (.spT (.lf 40267539 43081447) (.lf 45512097 48770459))))) (.spC (.spC (.spC (.spT (.lf 40223113 43037389) (.lf 45512119 48681958)) (.spT (.lf 40267558 42992944) (.lf 45512119 48593067))) (.spC (.spT (.lf 40267548 42904032) (.lf 45512108 48504155)) (.spT (.lf 40247896 42817918) (.lf 45489896 48415307)))) (.spC (.spC (.spT (.lf 40247906 42729112) (.lf 45489907 48326503)) (.spT (.lf 40247906 42640265) (.lf 45489907 48237656))) (.spC (.spT (.lf 40247906 42573629) (.lf 45489907 48171020)) (.spT (.lf 40247906 42484782) (.lf 45489907 48082173))))))) = true) :=
  c4_B9_sub_105

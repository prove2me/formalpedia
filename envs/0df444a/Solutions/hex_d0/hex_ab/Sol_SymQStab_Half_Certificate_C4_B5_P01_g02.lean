-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:05.114056+00:00
-- url     : https://prove2.me/submissions/d1c3ca47-b682-4476-aaaf-f6d8d40aa41e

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

private theorem c4_B5_sub_37_p0 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.lf 17630328 24316146) (.lf 17630328 24316146)) (.spT (.lf 18495987 18495987) (.lf 17552737 24204071))) (.lf 22156789 30556364)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p1 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18398214 18398214) (.lf 17482892 24083845)) (.spT (.lf 18301909 18301909) (.lf 17406510 23965029))) (.lf 22027469 30340831)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p2 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18207039 18207039) (.lf 17330028 23851526)) (.spT (.lf 18113572 18113572) (.lf 17270968 23750279))) (.lf 21898652 30147856)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p3 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18021477 18021477) (.lf 17203716 23641701)) (.spT (.lf 17930725 17930725) (.lf 17145000 23541045))) (.lf 21770839 29934834)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p4 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17841287 17841287) (.lf 17074687 23428556)) (.spT (.lf 17753134 17753134) (.lf 17008570 23329381))) (.lf 21665182 29744703)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p5 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17666239 17666239) (.lf 16942067 23226298)) (.spT (.lf 17580575 17580575) (.lf 16876336 23127702))) (.lf 21538609 29554842)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p6 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17496117 17496117) (.lf 16810572 23019259)) (.spT (.lf 14423079 19748719) (.lf 16745161 22921142))) (.lf 21433807 29366067)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p7 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14341290 19635583) (.lf 16688046 22829779)) (.spT (.lf 14292344 19565119) (.lf 16631091 22748414))) (.lf 21329455 29178234)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p8 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14243480 19479428) (.lf 16574231 22651839)) (.spT (.lf 14194796 19393156) (.lf 16517581 22554725))) (.lf 21215016 29002489)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p9 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14088948 19259551) (.lf 16469273 22476206)) (.spT (.lf 14033805 19175453) (.lf 16404814 22379518))) (.lf 21121923 28847333)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p10 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14043165 19103051) (.lf 16341137 22294680)) (.spT (.lf 14001821 19016229) (.lf 16293028 22198461))) (.lf 21019289 28682958)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p11 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13893732 18952651) (.lf 16241075 22124736)) (.spT (.lf 13776476 18807006) (.lf 16177880 22029944))) (.lf 20916855 28519065)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p12 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13736372 18679295) (.lf 16130786 21955861)) (.spT (.lf 13696168 18594461) (.lf 16083574 21861437))) (.lf 20835618 28356830)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p13 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13642772 18521719) (.lf 16020870 21775959)) (.spT (.lf 13602724 18452892) (.lf 15973842 21697579))) (.lf 20754387 28214677)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p14 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13563092 18394849) (.lf 15927301 21630082)) (.spT (.lf 13523240 18310757) (.lf 15880502 21536484))) (.lf 20653382 28053064)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_37_p15 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13478537 18252689) (.lf 15828007 21467753)) (.spT (.lf 13377594 18123505) (.lf 15781861 21390843))) (.lf 20572862 27912154)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_37 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17630328 24316146) (.lf 17630328 24316146)) (.spT (.lf 18495987 18495987) (.lf 17552737 24204071))) (.lf 22156789 30556364)) (.spT (.spC (.spT (.lf 18398214 18398214) (.lf 17482892 24083845)) (.spT (.lf 18301909 18301909) (.lf 17406510 23965029))) (.lf 22027469 30340831))) (.spC (.spT (.spC (.spT (.lf 18207039 18207039) (.lf 17330028 23851526)) (.spT (.lf 18113572 18113572) (.lf 17270968 23750279))) (.lf 21898652 30147856)) (.spT (.spC (.spT (.lf 18021477 18021477) (.lf 17203716 23641701)) (.spT (.lf 17930725 17930725) (.lf 17145000 23541045))) (.lf 21770839 29934834)))) (.spC (.spC (.spT (.spC (.spT (.lf 17841287 17841287) (.lf 17074687 23428556)) (.spT (.lf 17753134 17753134) (.lf 17008570 23329381))) (.lf 21665182 29744703)) (.spT (.spC (.spT (.lf 17666239 17666239) (.lf 16942067 23226298)) (.spT (.lf 17580575 17580575) (.lf 16876336 23127702))) (.lf 21538609 29554842))) (.spC (.spT (.spC (.spT (.lf 17496117 17496117) (.lf 16810572 23019259)) (.spT (.lf 14423079 19748719) (.lf 16745161 22921142))) (.lf 21433807 29366067)) (.spT (.spC (.spT (.lf 14341290 19635583) (.lf 16688046 22829779)) (.spT (.lf 14292344 19565119) (.lf 16631091 22748414))) (.lf 21329455 29178234))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14243480 19479428) (.lf 16574231 22651839)) (.spT (.lf 14194796 19393156) (.lf 16517581 22554725))) (.lf 21215016 29002489)) (.spT (.spC (.spT (.lf 14088948 19259551) (.lf 16469273 22476206)) (.spT (.lf 14033805 19175453) (.lf 16404814 22379518))) (.lf 21121923 28847333))) (.spC (.spT (.spC (.spT (.lf 14043165 19103051) (.lf 16341137 22294680)) (.spT (.lf 14001821 19016229) (.lf 16293028 22198461))) (.lf 21019289 28682958)) (.spT (.spC (.spT (.lf 13893732 18952651) (.lf 16241075 22124736)) (.spT (.lf 13776476 18807006) (.lf 16177880 22029944))) (.lf 20916855 28519065)))) (.spC (.spC (.spT (.spC (.spT (.lf 13736372 18679295) (.lf 16130786 21955861)) (.spT (.lf 13696168 18594461) (.lf 16083574 21861437))) (.lf 20835618 28356830)) (.spT (.spC (.spT (.lf 13642772 18521719) (.lf 16020870 21775959)) (.spT (.lf 13602724 18452892) (.lf 15973842 21697579))) (.lf 20754387 28214677))) (.spC (.spT (.spC (.spT (.lf 13563092 18394849) (.lf 15927301 21630082)) (.spT (.lf 13523240 18310757) (.lf 15880502 21536484))) (.lf 20653382 28053064)) (.spT (.spC (.spT (.lf 13478537 18252689) (.lf 15828007 21467753)) (.spT (.lf 13377594 18123505) (.lf 15781861 21390843))) (.lf 20572862 27912154)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩) (by decide +kernel) c4_B5_sub_37_p0 c4_B5_sub_37_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩) (by decide +kernel) c4_B5_sub_37_p2 c4_B5_sub_37_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩) (by decide +kernel) c4_B5_sub_37_p4 c4_B5_sub_37_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) c4_B5_sub_37_p6 c4_B5_sub_37_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩) (by decide +kernel) c4_B5_sub_37_p8 c4_B5_sub_37_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩) (by decide +kernel) c4_B5_sub_37_p10 c4_B5_sub_37_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩) (by decide +kernel) c4_B5_sub_37_p12 c4_B5_sub_37_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) c4_B5_sub_37_p14 c4_B5_sub_37_p15))))

private theorem c4_B5_sub_38_p0 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13327811 18062712) (.lf 15723132 21317892)) (.spT (.lf 13301831 18007759) (.lf 15692483 21256593))) (.lf 20496304 27775842)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p1 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13256442 17939665) (.lf 15638936 21177413)) (.spT (.lf 13224093 17871241) (.lf 15600773 21101088))) (.lf 20416396 27655980)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p2 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13124663 17751800) (.lf 15555157 21032966)) (.spT (.lf 13086175 17685395) (.lf 15509540 20956939))) (.lf 20336799 27516686)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p3 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13047936 17627217) (.lf 15464220 20889201)) (.spT (.lf 13009597 17546102) (.lf 15418782 20828616))) (.lf 20257514 27377936)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p4 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12978087 17483622) (.lf 15381437 20758186)) (.spT (.lf 12910333 17418493) (.lf 15336637 20683519))) (.lf 20178918 27259926)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p5 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12855222 17340867) (.lf 15306682 20629412)) (.spT (.lf 12805201 17279214) (.lf 15247123 20554963))) (.lf 20119915 27141921)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p6 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12780118 17223121) (.lf 15217256 20492454)) (.spT (.lf 12742749 17165939) (.lf 15172762 20425712))) (.lf 20041360 27024030)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p7 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12705453 17114447) (.lf 15128353 20364679)) (.spT (.lf 12651124 17002669) (.lf 15098777 20305526))) (.lf 19982702 26906715)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p8 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12614702 16945923) (.lf 15055309 20239272)) (.spT (.lf 12577673 16889300) (.lf 15011115 20172981))) (.lf 19905678 26792919)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p9 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12516347 16842721) (.lf 14972826 20118026)) (.spT (.lf 12485967 16792524) (.lf 14936484 20059880))) (.lf 19847474 26676512)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p10 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12455409 16686531) (.lf 14899929 20004094)) (.spT (.lf 12425119 16694684) (.lf 14863694 19946117))) (.lf 19789270 26579581)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p11 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12394829 16533796) (.lf 14827459 19893142)) (.spT (.lf 12364627 16592506) (.lf 14791329 19828109))) (.lf 19731407 26463854)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p12 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12334800 16430381) (.lf 14755648 19773458)) (.spT (.lf 12195655 16379271) (.lf 14726829 19715818))) (.lf 19674198 26368348)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p13 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12161726 16335699) (.lf 14685858 19662964)) (.spT (.lf 12138054 16292151) (.lf 14657273 19612939))) (.lf 19616615 26272377)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p14 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12108405 16245395) (.lf 14621471 19558072)) (.spT (.lf 12078902 16196463) (.lf 14585843 19501068))) (.lf 19559162 26176629)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_38_p15 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12055356 16095421) (.lf 14557411 19450449)) (.spT (.lf 12020037 16048385) (.lf 14514762 19393584))) (.lf 19511504 26081312)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_38 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13327811 18062712) (.lf 15723132 21317892)) (.spT (.lf 13301831 18007759) (.lf 15692483 21256593))) (.lf 20496304 27775842)) (.spT (.spC (.spT (.lf 13256442 17939665) (.lf 15638936 21177413)) (.spT (.lf 13224093 17871241) (.lf 15600773 21101088))) (.lf 20416396 27655980))) (.spC (.spT (.spC (.spT (.lf 13124663 17751800) (.lf 15555157 21032966)) (.spT (.lf 13086175 17685395) (.lf 15509540 20956939))) (.lf 20336799 27516686)) (.spT (.spC (.spT (.lf 13047936 17627217) (.lf 15464220 20889201)) (.spT (.lf 13009597 17546102) (.lf 15418782 20828616))) (.lf 20257514 27377936)))) (.spC (.spC (.spT (.spC (.spT (.lf 12978087 17483622) (.lf 15381437 20758186)) (.spT (.lf 12910333 17418493) (.lf 15336637 20683519))) (.lf 20178918 27259926)) (.spT (.spC (.spT (.lf 12855222 17340867) (.lf 15306682 20629412)) (.spT (.lf 12805201 17279214) (.lf 15247123 20554963))) (.lf 20119915 27141921))) (.spC (.spT (.spC (.spT (.lf 12780118 17223121) (.lf 15217256 20492454)) (.spT (.lf 12742749 17165939) (.lf 15172762 20425712))) (.lf 20041360 27024030)) (.spT (.spC (.spT (.lf 12705453 17114447) (.lf 15128353 20364679)) (.spT (.lf 12651124 17002669) (.lf 15098777 20305526))) (.lf 19982702 26906715))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12614702 16945923) (.lf 15055309 20239272)) (.spT (.lf 12577673 16889300) (.lf 15011115 20172981))) (.lf 19905678 26792919)) (.spT (.spC (.spT (.lf 12516347 16842721) (.lf 14972826 20118026)) (.spT (.lf 12485967 16792524) (.lf 14936484 20059880))) (.lf 19847474 26676512))) (.spC (.spT (.spC (.spT (.lf 12455409 16686531) (.lf 14899929 20004094)) (.spT (.lf 12425119 16694684) (.lf 14863694 19946117))) (.lf 19789270 26579581)) (.spT (.spC (.spT (.lf 12394829 16533796) (.lf 14827459 19893142)) (.spT (.lf 12364627 16592506) (.lf 14791329 19828109))) (.lf 19731407 26463854)))) (.spC (.spC (.spT (.spC (.spT (.lf 12334800 16430381) (.lf 14755648 19773458)) (.spT (.lf 12195655 16379271) (.lf 14726829 19715818))) (.lf 19674198 26368348)) (.spT (.spC (.spT (.lf 12161726 16335699) (.lf 14685858 19662964)) (.spT (.lf 12138054 16292151) (.lf 14657273 19612939))) (.lf 19616615 26272377))) (.spC (.spT (.spC (.spT (.lf 12108405 16245395) (.lf 14621471 19558072)) (.spT (.lf 12078902 16196463) (.lf 14585843 19501068))) (.lf 19559162 26176629)) (.spT (.spC (.spT (.lf 12055356 16095421) (.lf 14557411 19450449)) (.spT (.lf 12020037 16048385) (.lf 14514762 19393584))) (.lf 19511504 26081312)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) c4_B5_sub_38_p0 c4_B5_sub_38_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) c4_B5_sub_38_p2 c4_B5_sub_38_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B5_sub_38_p4 c4_B5_sub_38_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B5_sub_38_p6 c4_B5_sub_38_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B5_sub_38_p8 c4_B5_sub_38_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B5_sub_38_p10 c4_B5_sub_38_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B5_sub_38_p12 c4_B5_sub_38_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B5_sub_38_p14 c4_B5_sub_38_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17630328 24316146) (.lf 17630328 24316146)) (.spT (.lf 18495987 18495987) (.lf 17552737 24204071))) (.lf 22156789 30556364)) (.spT (.spC (.spT (.lf 18398214 18398214) (.lf 17482892 24083845)) (.spT (.lf 18301909 18301909) (.lf 17406510 23965029))) (.lf 22027469 30340831))) (.spC (.spT (.spC (.spT (.lf 18207039 18207039) (.lf 17330028 23851526)) (.spT (.lf 18113572 18113572) (.lf 17270968 23750279))) (.lf 21898652 30147856)) (.spT (.spC (.spT (.lf 18021477 18021477) (.lf 17203716 23641701)) (.spT (.lf 17930725 17930725) (.lf 17145000 23541045))) (.lf 21770839 29934834)))) (.spC (.spC (.spT (.spC (.spT (.lf 17841287 17841287) (.lf 17074687 23428556)) (.spT (.lf 17753134 17753134) (.lf 17008570 23329381))) (.lf 21665182 29744703)) (.spT (.spC (.spT (.lf 17666239 17666239) (.lf 16942067 23226298)) (.spT (.lf 17580575 17580575) (.lf 16876336 23127702))) (.lf 21538609 29554842))) (.spC (.spT (.spC (.spT (.lf 17496117 17496117) (.lf 16810572 23019259)) (.spT (.lf 14423079 19748719) (.lf 16745161 22921142))) (.lf 21433807 29366067)) (.spT (.spC (.spT (.lf 14341290 19635583) (.lf 16688046 22829779)) (.spT (.lf 14292344 19565119) (.lf 16631091 22748414))) (.lf 21329455 29178234))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14243480 19479428) (.lf 16574231 22651839)) (.spT (.lf 14194796 19393156) (.lf 16517581 22554725))) (.lf 21215016 29002489)) (.spT (.spC (.spT (.lf 14088948 19259551) (.lf 16469273 22476206)) (.spT (.lf 14033805 19175453) (.lf 16404814 22379518))) (.lf 21121923 28847333))) (.spC (.spT (.spC (.spT (.lf 14043165 19103051) (.lf 16341137 22294680)) (.spT (.lf 14001821 19016229) (.lf 16293028 22198461))) (.lf 21019289 28682958)) (.spT (.spC (.spT (.lf 13893732 18952651) (.lf 16241075 22124736)) (.spT (.lf 13776476 18807006) (.lf 16177880 22029944))) (.lf 20916855 28519065)))) (.spC (.spC (.spT (.spC (.spT (.lf 13736372 18679295) (.lf 16130786 21955861)) (.spT (.lf 13696168 18594461) (.lf 16083574 21861437))) (.lf 20835618 28356830)) (.spT (.spC (.spT (.lf 13642772 18521719) (.lf 16020870 21775959)) (.spT (.lf 13602724 18452892) (.lf 15973842 21697579))) (.lf 20754387 28214677))) (.spC (.spT (.spC (.spT (.lf 13563092 18394849) (.lf 15927301 21630082)) (.spT (.lf 13523240 18310757) (.lf 15880502 21536484))) (.lf 20653382 28053064)) (.spT (.spC (.spT (.lf 13478537 18252689) (.lf 15828007 21467753)) (.spT (.lf 13377594 18123505) (.lf 15781861 21390843))) (.lf 20572862 27912154)))))) = true) ∧
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13327811 18062712) (.lf 15723132 21317892)) (.spT (.lf 13301831 18007759) (.lf 15692483 21256593))) (.lf 20496304 27775842)) (.spT (.spC (.spT (.lf 13256442 17939665) (.lf 15638936 21177413)) (.spT (.lf 13224093 17871241) (.lf 15600773 21101088))) (.lf 20416396 27655980))) (.spC (.spT (.spC (.spT (.lf 13124663 17751800) (.lf 15555157 21032966)) (.spT (.lf 13086175 17685395) (.lf 15509540 20956939))) (.lf 20336799 27516686)) (.spT (.spC (.spT (.lf 13047936 17627217) (.lf 15464220 20889201)) (.spT (.lf 13009597 17546102) (.lf 15418782 20828616))) (.lf 20257514 27377936)))) (.spC (.spC (.spT (.spC (.spT (.lf 12978087 17483622) (.lf 15381437 20758186)) (.spT (.lf 12910333 17418493) (.lf 15336637 20683519))) (.lf 20178918 27259926)) (.spT (.spC (.spT (.lf 12855222 17340867) (.lf 15306682 20629412)) (.spT (.lf 12805201 17279214) (.lf 15247123 20554963))) (.lf 20119915 27141921))) (.spC (.spT (.spC (.spT (.lf 12780118 17223121) (.lf 15217256 20492454)) (.spT (.lf 12742749 17165939) (.lf 15172762 20425712))) (.lf 20041360 27024030)) (.spT (.spC (.spT (.lf 12705453 17114447) (.lf 15128353 20364679)) (.spT (.lf 12651124 17002669) (.lf 15098777 20305526))) (.lf 19982702 26906715))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12614702 16945923) (.lf 15055309 20239272)) (.spT (.lf 12577673 16889300) (.lf 15011115 20172981))) (.lf 19905678 26792919)) (.spT (.spC (.spT (.lf 12516347 16842721) (.lf 14972826 20118026)) (.spT (.lf 12485967 16792524) (.lf 14936484 20059880))) (.lf 19847474 26676512))) (.spC (.spT (.spC (.spT (.lf 12455409 16686531) (.lf 14899929 20004094)) (.spT (.lf 12425119 16694684) (.lf 14863694 19946117))) (.lf 19789270 26579581)) (.spT (.spC (.spT (.lf 12394829 16533796) (.lf 14827459 19893142)) (.spT (.lf 12364627 16592506) (.lf 14791329 19828109))) (.lf 19731407 26463854)))) (.spC (.spC (.spT (.spC (.spT (.lf 12334800 16430381) (.lf 14755648 19773458)) (.spT (.lf 12195655 16379271) (.lf 14726829 19715818))) (.lf 19674198 26368348)) (.spT (.spC (.spT (.lf 12161726 16335699) (.lf 14685858 19662964)) (.spT (.lf 12138054 16292151) (.lf 14657273 19612939))) (.lf 19616615 26272377))) (.spC (.spT (.spC (.spT (.lf 12108405 16245395) (.lf 14621471 19558072)) (.spT (.lf 12078902 16196463) (.lf 14585843 19501068))) (.lf 19559162 26176629)) (.spT (.spC (.spT (.lf 12055356 16095421) (.lf 14557411 19450449)) (.spT (.lf 12020037 16048385) (.lf 14514762 19393584))) (.lf 19511504 26081312)))))) = true) :=
  ⟨c4_B5_sub_37, c4_B5_sub_38⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:42:27.880413+00:00
-- url     : https://prove2.me/submissions/7c60c276-a6c2-49cc-9ead-55abaebe1c0e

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

private theorem c4_B1a_sub_19_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9634521 9634521) (.lf 10348937 11136886)) (.spT (.lf 9617853 9617853) (.lf 10328764 11116713))) (.lf 15180974 15180974)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9601258 9601258) (.lf 10318648 11104822)) (.spT (.lf 9584737 9584737) (.lf 10298514 11084688))) (.lf 15150515 15150515)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19624811 19624811) (.lf 21002546 22671445)) (.spT (.lf 19596537 19596537) (.lf 20992305 22650965))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9568289 9568289) (.lf 10284681 11068724)) (.spT (.lf 9551912 9551912) (.lf 10269623 11053666))) (.lf 15120345 15120345)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9535608 9535608) (.lf 10255437 11035643)) (.spT (.lf 9519374 9519374) (.lf 10240444 11020649))) (.lf 15090457 15090457)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19568547 19568547) (.lf 20955132 22611035)) (.spT (.lf 19540838 19540838) (.lf 20934648 22590551))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9503212 9503212) (.lf 10220428 11000134)) (.spT (.lf 9487119 9487119) (.lf 10210457 10985177))) (.lf 15060850 15060850)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9471097 9471097) (.lf 10190544 10969692)) (.spT (.lf 9455144 9455144) (.lf 10175631 10949808))) (.lf 15031519 15031519)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p8 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19513405 19513405) (.lf 20904011 22560774)) (.spT (.lf 19486244 19486244) (.lf 20883597 22530153))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p9 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9439260 9439260) (.lf 10166419 10934170)) (.spT (.lf 9423444 9423444) (.lf 10146620 10919321))) (.lf 15002460 15002460)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p10 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9407697 9407697) (.lf 10131743 10903708)) (.spT (.lf 9392017 9392017) (.lf 10121863 10888888))) (.lf 14973670 14973670)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_19_p11 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19459353 19459353) (.lf 20863213 22504293)) (.spT (.lf 19432728 19432728) (.lf 20832681 22473761))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_19 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9634521 9634521) (.lf 10348937 11136886)) (.spT (.lf 9617853 9617853) (.lf 10328764 11116713))) (.lf 15180974 15180974)) (.spT (.spC (.spT (.lf 9601258 9601258) (.lf 10318648 11104822)) (.spT (.lf 9584737 9584737) (.lf 10298514 11084688))) (.lf 15150515 15150515))) (.spC (.spT (.lf 19624811 19624811) (.lf 21002546 22671445)) (.spT (.lf 19596537 19596537) (.lf 20992305 22650965)))) (.spT (.spC (.spT (.spC (.spT (.lf 9568289 9568289) (.lf 10284681 11068724)) (.spT (.lf 9551912 9551912) (.lf 10269623 11053666))) (.lf 15120345 15120345)) (.spT (.spC (.spT (.lf 9535608 9535608) (.lf 10255437 11035643)) (.spT (.lf 9519374 9519374) (.lf 10240444 11020649))) (.lf 15090457 15090457))) (.spC (.spT (.lf 19568547 19568547) (.lf 20955132 22611035)) (.spT (.lf 19540838 19540838) (.lf 20934648 22590551))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9503212 9503212) (.lf 10220428 11000134)) (.spT (.lf 9487119 9487119) (.lf 10210457 10985177))) (.lf 15060850 15060850)) (.spT (.spC (.spT (.lf 9471097 9471097) (.lf 10190544 10969692)) (.spT (.lf 9455144 9455144) (.lf 10175631 10949808))) (.lf 15031519 15031519))) (.spC (.spT (.lf 19513405 19513405) (.lf 20904011 22560774)) (.spT (.lf 19486244 19486244) (.lf 20883597 22530153)))) (.spT (.spC (.spT (.spC (.spT (.lf 9439260 9439260) (.lf 10166419 10934170)) (.spT (.lf 9423444 9423444) (.lf 10146620 10919321))) (.lf 15002460 15002460)) (.spT (.spC (.spT (.lf 9407697 9407697) (.lf 10131743 10903708)) (.spT (.lf 9392017 9392017) (.lf 10121863 10888888))) (.lf 14973670 14973670))) (.spC (.spT (.lf 19459353 19459353) (.lf 20863213 22504293)) (.spT (.lf 19432728 19432728) (.lf 20832681 22473761)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩) (by decide +kernel) c4_B1a_sub_19_p0 c4_B1a_sub_19_p1) c4_B1a_sub_19_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩) (by decide +kernel) c4_B1a_sub_19_p3 c4_B1a_sub_19_p4) c4_B1a_sub_19_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩) (by decide +kernel) c4_B1a_sub_19_p6 c4_B1a_sub_19_p7) c4_B1a_sub_19_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩) (by decide +kernel) c4_B1a_sub_19_p9 c4_B1a_sub_19_p10) c4_B1a_sub_19_p11)))

private theorem c4_B1a_sub_20_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9376404 9376404) (.lf 10102200 10871073)) (.spT (.lf 9360858 9360858) (.lf 10092345 10851361))) (.lf 14945146 14945146)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9345379 9345379) (.lf 10077513 10838397)) (.spT (.lf 9329965 9329965) (.lf 10057849 10818733))) (.lf 14916883 14916883)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19406364 19406364) (.lf 20812468 22452317)) (.spT (.lf 19380259 19380259) (.lf 20792183 22421890))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9314616 9314616) (.lf 10048998 10807949)) (.spT (.lf 9299333 9299333) (.lf 10034277 10793228))) (.lf 14888879 14888879)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9284114 9284114) (.lf 10019643 10777656)) (.spT (.lf 9268960 9268960) (.lf 10000074 10767871))) (.lf 14861130 14861130)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19354409 19354409) (.lf 20755163 22392513)) (.spT (.lf 19328811 19328811) (.lf 20745019 22372224))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9253869 9253869) (.lf 9986700 10746448)) (.spT (.lf 9238842 9238842) (.lf 9976985 10731876))) (.lf 14833634 14833634)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9223878 9223878) (.lf 9961096 10711685)) (.spT (.lf 9208976 9208976) (.lf 9946483 10701943))) (.lf 14806385 14806385)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p8 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19303462 19303462) (.lf 20714685 22340689)) (.spT (.lf 19278358 19278358) (.lf 20694466 22320470))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p9 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9194137 9194137) (.lf 9931942 10680571)) (.spT (.lf 9179359 9179359) (.lf 9922224 10665994))) (.lf 14779383 14779383)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p10 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9164643 9164643) (.lf 9904180 10654484)) (.spT (.lf 9149987 9149987) (.lf 9894522 10639997))) (.lf 14752622 14752622)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_20_p11 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19253497 19253497) (.lf 20674246 22296905)) (.spT (.lf 19228874 19228874) (.lf 20654076 22266650))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_20 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9376404 9376404) (.lf 10102200 10871073)) (.spT (.lf 9360858 9360858) (.lf 10092345 10851361))) (.lf 14945146 14945146)) (.spT (.spC (.spT (.lf 9345379 9345379) (.lf 10077513 10838397)) (.spT (.lf 9329965 9329965) (.lf 10057849 10818733))) (.lf 14916883 14916883))) (.spC (.spT (.lf 19406364 19406364) (.lf 20812468 22452317)) (.spT (.lf 19380259 19380259) (.lf 20792183 22421890)))) (.spT (.spC (.spT (.spC (.spT (.lf 9314616 9314616) (.lf 10048998 10807949)) (.spT (.lf 9299333 9299333) (.lf 10034277 10793228))) (.lf 14888879 14888879)) (.spT (.spC (.spT (.lf 9284114 9284114) (.lf 10019643 10777656)) (.spT (.lf 9268960 9268960) (.lf 10000074 10767871))) (.lf 14861130 14861130))) (.spC (.spT (.lf 19354409 19354409) (.lf 20755163 22392513)) (.spT (.lf 19328811 19328811) (.lf 20745019 22372224))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9253869 9253869) (.lf 9986700 10746448)) (.spT (.lf 9238842 9238842) (.lf 9976985 10731876))) (.lf 14833634 14833634)) (.spT (.spC (.spT (.lf 9223878 9223878) (.lf 9961096 10711685)) (.spT (.lf 9208976 9208976) (.lf 9946483 10701943))) (.lf 14806385 14806385))) (.spC (.spT (.lf 19303462 19303462) (.lf 20714685 22340689)) (.spT (.lf 19278358 19278358) (.lf 20694466 22320470)))) (.spT (.spC (.spT (.spC (.spT (.lf 9194137 9194137) (.lf 9931942 10680571)) (.spT (.lf 9179359 9179359) (.lf 9922224 10665994))) (.lf 14779383 14779383)) (.spT (.spC (.spT (.lf 9164643 9164643) (.lf 9904180 10654484)) (.spT (.lf 9149987 9149987) (.lf 9894522 10639997))) (.lf 14752622 14752622))) (.spC (.spT (.lf 19253497 19253497) (.lf 20674246 22296905)) (.spT (.lf 19228874 19228874) (.lf 20654076 22266650)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩) (by decide +kernel) c4_B1a_sub_20_p0 c4_B1a_sub_20_p1) c4_B1a_sub_20_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩) (by decide +kernel) c4_B1a_sub_20_p3 c4_B1a_sub_20_p4) c4_B1a_sub_20_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩) (by decide +kernel) c4_B1a_sub_20_p6 c4_B1a_sub_20_p7) c4_B1a_sub_20_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩) (by decide +kernel) c4_B1a_sub_20_p9 c4_B1a_sub_20_p10) c4_B1a_sub_20_p11)))

private theorem c4_B1a_sub_21_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9135393 9135393) (.lf 9875815 10624953)) (.spT (.lf 9120859 9120859) (.lf 9866180 10610501))) (.lf 14726101 14726101)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9106384 9106384) (.lf 9851794 10593765)) (.spT (.lf 9091970 9091970) (.lf 9837369 10579340))) (.lf 14699817 14699817)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19204488 19204488) (.lf 20627158 22243340)) (.spT (.lf 19180334 19180334) (.lf 20606995 22223177))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9077614 9077614) (.lf 9822968 10563609)) (.spT (.lf 9063317 9063317) (.lf 9813376 10554016))) (.lf 14673765 14673765)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9049079 9049079) (.lf 9799580 10534704)) (.spT (.lf 9034899 9034899) (.lf 9785253 10520378))) (.lf 14647944 14647944)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19156411 19156411) (.lf 20586905 22189548)) (.spT (.lf 19132715 19132715) (.lf 20556734 22169434))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9020776 9020776) (.lf 9770922 10504508)) (.spT (.lf 9006711 9006711) (.lf 9756630 10490216))) (.lf 14622351 14622351)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8992703 8992703) (.lf 9746535 10478926)) (.spT (.lf 8978751 8978751) (.lf 9732236 10459861))) (.lf 14596982 14596982)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p8 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19109243 19109243) (.lf 20546740 22148138)) (.spT (.lf 19085992 19085992) (.lf 20526695 22128093))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p9 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8964856 8964856) (.lf 9723802 10447193)) (.spT (.lf 8951017 8951017) (.lf 9704866 10437725))) (.lf 14571836 14571836)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p10 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8937233 8937233) (.lf 9690594 10420199)) (.spT (.lf 8923505 8923505) (.lf 9681149 10401309))) (.lf 14546908 14546908)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_21_p11 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19062961 19062961) (.lf 20506649 22101544)) (.spT (.lf 19040145 19040145) (.lf 20486642 22081538))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_21 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9135393 9135393) (.lf 9875815 10624953)) (.spT (.lf 9120859 9120859) (.lf 9866180 10610501))) (.lf 14726101 14726101)) (.spT (.spC (.spT (.lf 9106384 9106384) (.lf 9851794 10593765)) (.spT (.lf 9091970 9091970) (.lf 9837369 10579340))) (.lf 14699817 14699817))) (.spC (.spT (.lf 19204488 19204488) (.lf 20627158 22243340)) (.spT (.lf 19180334 19180334) (.lf 20606995 22223177)))) (.spT (.spC (.spT (.spC (.spT (.lf 9077614 9077614) (.lf 9822968 10563609)) (.spT (.lf 9063317 9063317) (.lf 9813376 10554016))) (.lf 14673765 14673765)) (.spT (.spC (.spT (.lf 9049079 9049079) (.lf 9799580 10534704)) (.spT (.lf 9034899 9034899) (.lf 9785253 10520378))) (.lf 14647944 14647944))) (.spC (.spT (.lf 19156411 19156411) (.lf 20586905 22189548)) (.spT (.lf 19132715 19132715) (.lf 20556734 22169434))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9020776 9020776) (.lf 9770922 10504508)) (.spT (.lf 9006711 9006711) (.lf 9756630 10490216))) (.lf 14622351 14622351)) (.spT (.spC (.spT (.lf 8992703 8992703) (.lf 9746535 10478926)) (.spT (.lf 8978751 8978751) (.lf 9732236 10459861))) (.lf 14596982 14596982))) (.spC (.spT (.lf 19109243 19109243) (.lf 20546740 22148138)) (.spT (.lf 19085992 19085992) (.lf 20526695 22128093)))) (.spT (.spC (.spT (.spC (.spT (.lf 8964856 8964856) (.lf 9723802 10447193)) (.spT (.lf 8951017 8951017) (.lf 9704866 10437725))) (.lf 14571836 14571836)) (.spT (.spC (.spT (.lf 8937233 8937233) (.lf 9690594 10420199)) (.spT (.lf 8923505 8923505) (.lf 9681149 10401309))) (.lf 14546908 14546908))) (.spC (.spT (.lf 19062961 19062961) (.lf 20506649 22101544)) (.spT (.lf 19040145 19040145) (.lf 20486642 22081538)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩) (by decide +kernel) c4_B1a_sub_21_p0 c4_B1a_sub_21_p1) c4_B1a_sub_21_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩) (by decide +kernel) c4_B1a_sub_21_p3 c4_B1a_sub_21_p4) c4_B1a_sub_21_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩) (by decide +kernel) c4_B1a_sub_21_p6 c4_B1a_sub_21_p7) c4_B1a_sub_21_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩) (by decide +kernel) c4_B1a_sub_21_p9 c4_B1a_sub_21_p10) c4_B1a_sub_21_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9634521 9634521) (.lf 10348937 11136886)) (.spT (.lf 9617853 9617853) (.lf 10328764 11116713))) (.lf 15180974 15180974)) (.spT (.spC (.spT (.lf 9601258 9601258) (.lf 10318648 11104822)) (.spT (.lf 9584737 9584737) (.lf 10298514 11084688))) (.lf 15150515 15150515))) (.spC (.spT (.lf 19624811 19624811) (.lf 21002546 22671445)) (.spT (.lf 19596537 19596537) (.lf 20992305 22650965)))) (.spT (.spC (.spT (.spC (.spT (.lf 9568289 9568289) (.lf 10284681 11068724)) (.spT (.lf 9551912 9551912) (.lf 10269623 11053666))) (.lf 15120345 15120345)) (.spT (.spC (.spT (.lf 9535608 9535608) (.lf 10255437 11035643)) (.spT (.lf 9519374 9519374) (.lf 10240444 11020649))) (.lf 15090457 15090457))) (.spC (.spT (.lf 19568547 19568547) (.lf 20955132 22611035)) (.spT (.lf 19540838 19540838) (.lf 20934648 22590551))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9503212 9503212) (.lf 10220428 11000134)) (.spT (.lf 9487119 9487119) (.lf 10210457 10985177))) (.lf 15060850 15060850)) (.spT (.spC (.spT (.lf 9471097 9471097) (.lf 10190544 10969692)) (.spT (.lf 9455144 9455144) (.lf 10175631 10949808))) (.lf 15031519 15031519))) (.spC (.spT (.lf 19513405 19513405) (.lf 20904011 22560774)) (.spT (.lf 19486244 19486244) (.lf 20883597 22530153)))) (.spT (.spC (.spT (.spC (.spT (.lf 9439260 9439260) (.lf 10166419 10934170)) (.spT (.lf 9423444 9423444) (.lf 10146620 10919321))) (.lf 15002460 15002460)) (.spT (.spC (.spT (.lf 9407697 9407697) (.lf 10131743 10903708)) (.spT (.lf 9392017 9392017) (.lf 10121863 10888888))) (.lf 14973670 14973670))) (.spC (.spT (.lf 19459353 19459353) (.lf 20863213 22504293)) (.spT (.lf 19432728 19432728) (.lf 20832681 22473761)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9376404 9376404) (.lf 10102200 10871073)) (.spT (.lf 9360858 9360858) (.lf 10092345 10851361))) (.lf 14945146 14945146)) (.spT (.spC (.spT (.lf 9345379 9345379) (.lf 10077513 10838397)) (.spT (.lf 9329965 9329965) (.lf 10057849 10818733))) (.lf 14916883 14916883))) (.spC (.spT (.lf 19406364 19406364) (.lf 20812468 22452317)) (.spT (.lf 19380259 19380259) (.lf 20792183 22421890)))) (.spT (.spC (.spT (.spC (.spT (.lf 9314616 9314616) (.lf 10048998 10807949)) (.spT (.lf 9299333 9299333) (.lf 10034277 10793228))) (.lf 14888879 14888879)) (.spT (.spC (.spT (.lf 9284114 9284114) (.lf 10019643 10777656)) (.spT (.lf 9268960 9268960) (.lf 10000074 10767871))) (.lf 14861130 14861130))) (.spC (.spT (.lf 19354409 19354409) (.lf 20755163 22392513)) (.spT (.lf 19328811 19328811) (.lf 20745019 22372224))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9253869 9253869) (.lf 9986700 10746448)) (.spT (.lf 9238842 9238842) (.lf 9976985 10731876))) (.lf 14833634 14833634)) (.spT (.spC (.spT (.lf 9223878 9223878) (.lf 9961096 10711685)) (.spT (.lf 9208976 9208976) (.lf 9946483 10701943))) (.lf 14806385 14806385))) (.spC (.spT (.lf 19303462 19303462) (.lf 20714685 22340689)) (.spT (.lf 19278358 19278358) (.lf 20694466 22320470)))) (.spT (.spC (.spT (.spC (.spT (.lf 9194137 9194137) (.lf 9931942 10680571)) (.spT (.lf 9179359 9179359) (.lf 9922224 10665994))) (.lf 14779383 14779383)) (.spT (.spC (.spT (.lf 9164643 9164643) (.lf 9904180 10654484)) (.spT (.lf 9149987 9149987) (.lf 9894522 10639997))) (.lf 14752622 14752622))) (.spC (.spT (.lf 19253497 19253497) (.lf 20674246 22296905)) (.spT (.lf 19228874 19228874) (.lf 20654076 22266650)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9135393 9135393) (.lf 9875815 10624953)) (.spT (.lf 9120859 9120859) (.lf 9866180 10610501))) (.lf 14726101 14726101)) (.spT (.spC (.spT (.lf 9106384 9106384) (.lf 9851794 10593765)) (.spT (.lf 9091970 9091970) (.lf 9837369 10579340))) (.lf 14699817 14699817))) (.spC (.spT (.lf 19204488 19204488) (.lf 20627158 22243340)) (.spT (.lf 19180334 19180334) (.lf 20606995 22223177)))) (.spT (.spC (.spT (.spC (.spT (.lf 9077614 9077614) (.lf 9822968 10563609)) (.spT (.lf 9063317 9063317) (.lf 9813376 10554016))) (.lf 14673765 14673765)) (.spT (.spC (.spT (.lf 9049079 9049079) (.lf 9799580 10534704)) (.spT (.lf 9034899 9034899) (.lf 9785253 10520378))) (.lf 14647944 14647944))) (.spC (.spT (.lf 19156411 19156411) (.lf 20586905 22189548)) (.spT (.lf 19132715 19132715) (.lf 20556734 22169434))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9020776 9020776) (.lf 9770922 10504508)) (.spT (.lf 9006711 9006711) (.lf 9756630 10490216))) (.lf 14622351 14622351)) (.spT (.spC (.spT (.lf 8992703 8992703) (.lf 9746535 10478926)) (.spT (.lf 8978751 8978751) (.lf 9732236 10459861))) (.lf 14596982 14596982))) (.spC (.spT (.lf 19109243 19109243) (.lf 20546740 22148138)) (.spT (.lf 19085992 19085992) (.lf 20526695 22128093)))) (.spT (.spC (.spT (.spC (.spT (.lf 8964856 8964856) (.lf 9723802 10447193)) (.spT (.lf 8951017 8951017) (.lf 9704866 10437725))) (.lf 14571836 14571836)) (.spT (.spC (.spT (.lf 8937233 8937233) (.lf 9690594 10420199)) (.spT (.lf 8923505 8923505) (.lf 9681149 10401309))) (.lf 14546908 14546908))) (.spC (.spT (.lf 19062961 19062961) (.lf 20506649 22101544)) (.spT (.lf 19040145 19040145) (.lf 20486642 22081538)))))) = true) :=
  ⟨c4_B1a_sub_19, c4_B1a_sub_20, c4_B1a_sub_21⟩

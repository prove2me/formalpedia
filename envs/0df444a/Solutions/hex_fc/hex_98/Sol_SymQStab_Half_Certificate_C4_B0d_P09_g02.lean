-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P09_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:19:31.815542+00:00
-- url     : https://prove2.me/submissions/42a94188-9fe5-441b-b27f-2a87af10904e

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

private theorem c4_B0d_sub_166_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15584067 15584067) (.lf 16873808 17155945)) (.spT (.lf 15573601 15573601) (.lf 16865601 17147738))) (.lf 22832253 22832253)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15563179 15563179) (.lf 16857362 17128516)) (.spT (.lf 15552801 15552801) (.lf 16840964 17128516))) (.lf 22801704 22801704)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28634993 28634993) (.lf 31210171 31767981)) (.spT (.lf 28596680 28596680) (.lf 31194917 31722218))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15542465 15542465) (.lf 16832673 17104180)) (.spT (.lf 15532173 15532173) (.lf 16824485 17095993))) (.lf 22771409 22771409)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15521924 15521924) (.lf 16816203 17090654)) (.spT (.lf 15511717 15511717) (.lf 16799860 17074312))) (.lf 22741366 22741366)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28558686 28558686) (.lf 31134086 31691598)) (.spT (.lf 28521007 28521007) (.lf 31103652 31630730))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15501553 15501553) (.lf 16783486 17062232)) (.spT (.lf 15491431 15491431) (.lf 16783486 17054069))) (.lf 22711574 22711574)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15481352 15481352) (.lf 16767128 17037766)) (.spT (.lf 15471315 15471315) (.lf 16758973 17029611))) (.lf 22682029 22682029)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p8 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28483643 28483643) (.lf 31073455 31603062)) (.spT (.lf 28446590 28446590) (.lf 31043109 31557544))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p9 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15461320 15461320) (.lf 16742571 17021669)) (.spT (.lf 15451366 15451366) (.lf 16734427 17005383))) (.lf 22652731 22652731)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p10 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15441454 15441454) (.lf 16726252 16986311)) (.spT (.lf 15431584 15431584) (.lf 16709982 16986311))) (.lf 22623678 22623678)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_166_p11 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28409846 28409846) (.lf 30982567 31511916)) (.spT (.lf 28373408 28373408) (.lf 30967431 31481644))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_166 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15584067 15584067) (.lf 16873808 17155945)) (.spT (.lf 15573601 15573601) (.lf 16865601 17147738))) (.lf 22832253 22832253)) (.spT (.spC (.spT (.lf 15563179 15563179) (.lf 16857362 17128516)) (.spT (.lf 15552801 15552801) (.lf 16840964 17128516))) (.lf 22801704 22801704))) (.spC (.spT (.lf 28634993 28634993) (.lf 31210171 31767981)) (.spT (.lf 28596680 28596680) (.lf 31194917 31722218)))) (.spT (.spC (.spT (.spC (.spT (.lf 15542465 15542465) (.lf 16832673 17104180)) (.spT (.lf 15532173 15532173) (.lf 16824485 17095993))) (.lf 22771409 22771409)) (.spT (.spC (.spT (.lf 15521924 15521924) (.lf 16816203 17090654)) (.spT (.lf 15511717 15511717) (.lf 16799860 17074312))) (.lf 22741366 22741366))) (.spC (.spT (.lf 28558686 28558686) (.lf 31134086 31691598)) (.spT (.lf 28521007 28521007) (.lf 31103652 31630730))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15501553 15501553) (.lf 16783486 17062232)) (.spT (.lf 15491431 15491431) (.lf 16783486 17054069))) (.lf 22711574 22711574)) (.spT (.spC (.spT (.lf 15481352 15481352) (.lf 16767128 17037766)) (.spT (.lf 15471315 15471315) (.lf 16758973 17029611))) (.lf 22682029 22682029))) (.spC (.spT (.lf 28483643 28483643) (.lf 31073455 31603062)) (.spT (.lf 28446590 28446590) (.lf 31043109 31557544)))) (.spT (.spC (.spT (.spC (.spT (.lf 15461320 15461320) (.lf 16742571 17021669)) (.spT (.lf 15451366 15451366) (.lf 16734427 17005383))) (.lf 22652731 22652731)) (.spT (.spC (.spT (.lf 15441454 15441454) (.lf 16726252 16986311)) (.spT (.lf 15431584 15431584) (.lf 16709982 16986311))) (.lf 22623678 22623678))) (.spC (.spT (.lf 28409846 28409846) (.lf 30982567 31511916)) (.spT (.lf 28373408 28373408) (.lf 30967431 31481644)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩) (by decide +kernel) c4_B0d_sub_166_p0 c4_B0d_sub_166_p1) c4_B0d_sub_166_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩) (by decide +kernel) c4_B0d_sub_166_p3 c4_B0d_sub_166_p4) c4_B0d_sub_166_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩) (by decide +kernel) c4_B0d_sub_166_p6 c4_B0d_sub_166_p7) c4_B0d_sub_166_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩) (by decide +kernel) c4_B0d_sub_166_p9 c4_B0d_sub_166_p10) c4_B0d_sub_166_p11)))

private theorem c4_B0d_sub_167_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15421755 15421755) (.lf 16696582 16966098)) (.spT (.lf 15411967 15411967) (.lf 16696582 16966098))) (.lf 22594867 22594867)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15402221 15402221) (.lf 16685360 16952604)) (.spT (.lf 15392515 15392515) (.lf 16677245 16936373))) (.lf 22566297 22566297)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28337276 28337276) (.lf 30906822 31423655)) (.spT (.lf 28301445 28301445) (.lf 30891723 31393458))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15382849 15382849) (.lf 16668987 16928430)) (.spT (.lf 15373225 15373225) (.lf 16652780 16912223))) (.lf 22537967 22537967)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15363641 15363641) (.lf 16644645 16904143)) (.spT (.lf 15354097 15354097) (.lf 16636549 16896048))) (.lf 22509874 22509874)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28265915 28265915) (.lf 30846464 31347978)) (.spT (.lf 28230682 28230682) (.lf 30816341 31317855))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15344593 15344593) (.lf 16628410 16883933)) (.spT (.lf 15335130 15335130) (.lf 16612234 16875845))) (.lf 22482017 22482017)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15325706 15325706) (.lf 16604123 16859693)) (.spT (.lf 15316322 15316322) (.lf 16596043 16851613))) (.lf 22454394 22454394)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p8 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28195745 28195745) (.lf 30756277 31275376)) (.spT (.lf 28161102 28161102) (.lf 30726212 31215246))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p9 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15306977 15306977) (.lf 16582913 16847791)) (.spT (.lf 15297672 15297672) (.lf 16582913 16831581))) (.lf 22427003 22427003)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p10 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15288406 15288406) (.lf 16571705 16815387)) (.spT (.lf 15279180 15279180) (.lf 16555585 16815387))) (.lf 22399843 22399843)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_167_p11 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28126750 28126750) (.lf 30681298 31187866)) (.spT (.lf 28092687 28092687) (.lf 30666302 31142879))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_167 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15421755 15421755) (.lf 16696582 16966098)) (.spT (.lf 15411967 15411967) (.lf 16696582 16966098))) (.lf 22594867 22594867)) (.spT (.spC (.spT (.lf 15402221 15402221) (.lf 16685360 16952604)) (.spT (.lf 15392515 15392515) (.lf 16677245 16936373))) (.lf 22566297 22566297))) (.spC (.spT (.lf 28337276 28337276) (.lf 30906822 31423655)) (.spT (.lf 28301445 28301445) (.lf 30891723 31393458)))) (.spT (.spC (.spT (.spC (.spT (.lf 15382849 15382849) (.lf 16668987 16928430)) (.spT (.lf 15373225 15373225) (.lf 16652780 16912223))) (.lf 22537967 22537967)) (.spT (.spC (.spT (.lf 15363641 15363641) (.lf 16644645 16904143)) (.spT (.lf 15354097 15354097) (.lf 16636549 16896048))) (.lf 22509874 22509874))) (.spC (.spT (.lf 28265915 28265915) (.lf 30846464 31347978)) (.spT (.lf 28230682 28230682) (.lf 30816341 31317855))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15344593 15344593) (.lf 16628410 16883933)) (.spT (.lf 15335130 15335130) (.lf 16612234 16875845))) (.lf 22482017 22482017)) (.spT (.spC (.spT (.lf 15325706 15325706) (.lf 16604123 16859693)) (.spT (.lf 15316322 15316322) (.lf 16596043 16851613))) (.lf 22454394 22454394))) (.spC (.spT (.lf 28195745 28195745) (.lf 30756277 31275376)) (.spT (.lf 28161102 28161102) (.lf 30726212 31215246)))) (.spT (.spC (.spT (.spC (.spT (.lf 15306977 15306977) (.lf 16582913 16847791)) (.spT (.lf 15297672 15297672) (.lf 16582913 16831581))) (.lf 22427003 22427003)) (.spT (.spC (.spT (.lf 15288406 15288406) (.lf 16571705 16815387)) (.spT (.lf 15279180 15279180) (.lf 16555585 16815387))) (.lf 22399843 22399843))) (.spC (.spT (.lf 28126750 28126750) (.lf 30681298 31187866)) (.spT (.lf 28092687 28092687) (.lf 30666302 31142879)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩) (by decide +kernel) c4_B0d_sub_167_p0 c4_B0d_sub_167_p1) c4_B0d_sub_167_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩) (by decide +kernel) c4_B0d_sub_167_p3 c4_B0d_sub_167_p4) c4_B0d_sub_167_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩) (by decide +kernel) c4_B0d_sub_167_p6 c4_B0d_sub_167_p7) c4_B0d_sub_167_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩) (by decide +kernel) c4_B0d_sub_167_p9 c4_B0d_sub_167_p10) c4_B0d_sub_167_p11)))

private theorem c4_B0d_sub_168_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15269992 15269992) (.lf 16547584 16791547)) (.spT (.lf 15260843 15260843) (.lf 16539536 16791547))) (.lf 22372913 22372913)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15251733 15251733) (.lf 16531456 16775466)) (.spT (.lf 15242662 15242662) (.lf 16515375 16767425))) (.lf 22346209 22346209)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28058912 28058912) (.lf 30636699 31113038)) (.spT (.lf 28025423 28025423) (.lf 30576862 31053201))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15233629 15233629) (.lf 16515296 16759537)) (.spT (.lf 15224634 15224634) (.lf 16499231 16743472))) (.lf 22319732 22319732)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15215678 15215678) (.lf 16491175 16735463)) (.spT (.lf 15206760 15206760) (.lf 16483150 16727438))) (.lf 22293479 22293479)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27992216 27992216) (.lf 30547060 31031021)) (.spT (.lf 27959291 27959291) (.lf 30517199 30986231))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15197879 15197879) (.lf 16466943 16711565)) (.spT (.lf 15189037 15189037) (.lf 16466943 16703556))) (.lf 22267449 22267449)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15180232 15180232) (.lf 16450893 16695562)) (.spT (.lf 15171465 15171465) (.lf 16450893 16687561))) (.lf 22241640 22241640)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p8 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27926646 27926646) (.lf 30487397 30963263)) (.spT (.lf 27894278 27894278) (.lf 30457624 30918604))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p9 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15162735 15162735) (.lf 16434812 16675580)) (.spT (.lf 15154042 15154042) (.lf 16434812 16667587))) (.lf 22216051 22216051)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p10 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15145387 15145387) (.lf 16418794 16651615)) (.spT (.lf 15136768 15136768) (.lf 16410808 16643629))) (.lf 22190681 22190681)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_168_p11 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27862185 27862185) (.lf 30427910 30891476)) (.spT (.lf 27830367 27830367) (.lf 30383338 30846904))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_168 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15269992 15269992) (.lf 16547584 16791547)) (.spT (.lf 15260843 15260843) (.lf 16539536 16791547))) (.lf 22372913 22372913)) (.spT (.spC (.spT (.lf 15251733 15251733) (.lf 16531456 16775466)) (.spT (.lf 15242662 15242662) (.lf 16515375 16767425))) (.lf 22346209 22346209))) (.spC (.spT (.lf 28058912 28058912) (.lf 30636699 31113038)) (.spT (.lf 28025423 28025423) (.lf 30576862 31053201)))) (.spT (.spC (.spT (.spC (.spT (.lf 15233629 15233629) (.lf 16515296 16759537)) (.spT (.lf 15224634 15224634) (.lf 16499231 16743472))) (.lf 22319732 22319732)) (.spT (.spC (.spT (.lf 15215678 15215678) (.lf 16491175 16735463)) (.spT (.lf 15206760 15206760) (.lf 16483150 16727438))) (.lf 22293479 22293479))) (.spC (.spT (.lf 27992216 27992216) (.lf 30547060 31031021)) (.spT (.lf 27959291 27959291) (.lf 30517199 30986231))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15197879 15197879) (.lf 16466943 16711565)) (.spT (.lf 15189037 15189037) (.lf 16466943 16703556))) (.lf 22267449 22267449)) (.spT (.spC (.spT (.lf 15180232 15180232) (.lf 16450893 16695562)) (.spT (.lf 15171465 15171465) (.lf 16450893 16687561))) (.lf 22241640 22241640))) (.spC (.spT (.lf 27926646 27926646) (.lf 30487397 30963263)) (.spT (.lf 27894278 27894278) (.lf 30457624 30918604)))) (.spT (.spC (.spT (.spC (.spT (.lf 15162735 15162735) (.lf 16434812 16675580)) (.spT (.lf 15154042 15154042) (.lf 16434812 16667587))) (.lf 22216051 22216051)) (.spT (.spC (.spT (.lf 15145387 15145387) (.lf 16418794 16651615)) (.spT (.lf 15136768 15136768) (.lf 16410808 16643629))) (.lf 22190681 22190681))) (.spC (.spT (.lf 27862185 27862185) (.lf 30427910 30891476)) (.spT (.lf 27830367 27830367) (.lf 30383338 30846904)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩) (by decide +kernel) c4_B0d_sub_168_p0 c4_B0d_sub_168_p1) c4_B0d_sub_168_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩) (by decide +kernel) c4_B0d_sub_168_p3 c4_B0d_sub_168_p4) c4_B0d_sub_168_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩) (by decide +kernel) c4_B0d_sub_168_p6 c4_B0d_sub_168_p7) c4_B0d_sub_168_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩) (by decide +kernel) c4_B0d_sub_168_p9 c4_B0d_sub_168_p10) c4_B0d_sub_168_p11)))

private theorem c4_B0d_sub_169_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15128187 15128187) (.lf 16402853 16633105)) (.spT (.lf 15119642 15119642) (.lf 16394875 16625127))) (.lf 22165527 22165527)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15111134 15111134) (.lf 16381967 16623901)) (.spT (.lf 15102663 15102663) (.lf 16373960 16607887))) (.lf 22140588 22140588)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27798820 27798820) (.lf 30339082 30790327)) (.spT (.lf 27767543 27767543) (.lf 30309426 30760670))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15094228 15094228) (.lf 16370848 16595406)) (.spT (.lf 15085829 15085829) (.lf 16354923 16595406))) (.lf 22115863 22115863)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15077467 15077467) (.lf 16346914 16571542)) (.spT (.lf 15069140 15069140) (.lf 16346914 16571542))) (.lf 22091351 22091351)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27736535 27736535) (.lf 30279884 30718878)) (.spT (.lf 27705793 27705793) (.lf 30250285 30689279))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15060850 15060850) (.lf 16330880 16555769)) (.spT (.lf 15052595 15052595) (.lf 16322937 16547826))) (.lf 22067050 22067050)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15044376 15044376) (.lf 16314963 16539898)) (.spT (.lf 15036192 15036192) (.lf 16299092 16531963))) (.lf 22042959 22042959)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p8 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27675316 27675316) (.lf 30235485 30674286)) (.spT (.lf 27645102 27645102) (.lf 30176432 30615232))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p9 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15028045 15028045) (.lf 16294157 16524772)) (.spT (.lf 15019932 15019932) (.lf 16286193 16508845))) (.lf 22019075 22019075)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p10 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15011855 15011855) (.lf 16278276 16508917)) (.spT (.lf 15003813 15003813) (.lf 16278276 16493005))) (.lf 21995399 21995399)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_169_p11 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27615149 27615149) (.lf 30161784 30593372)) (.spT (.lf 27585455 27585455) (.lf 30132314 30563903))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_169 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15128187 15128187) (.lf 16402853 16633105)) (.spT (.lf 15119642 15119642) (.lf 16394875 16625127))) (.lf 22165527 22165527)) (.spT (.spC (.spT (.lf 15111134 15111134) (.lf 16381967 16623901)) (.spT (.lf 15102663 15102663) (.lf 16373960 16607887))) (.lf 22140588 22140588))) (.spC (.spT (.lf 27798820 27798820) (.lf 30339082 30790327)) (.spT (.lf 27767543 27767543) (.lf 30309426 30760670)))) (.spT (.spC (.spT (.spC (.spT (.lf 15094228 15094228) (.lf 16370848 16595406)) (.spT (.lf 15085829 15085829) (.lf 16354923 16595406))) (.lf 22115863 22115863)) (.spT (.spC (.spT (.lf 15077467 15077467) (.lf 16346914 16571542)) (.spT (.lf 15069140 15069140) (.lf 16346914 16571542))) (.lf 22091351 22091351))) (.spC (.spT (.lf 27736535 27736535) (.lf 30279884 30718878)) (.spT (.lf 27705793 27705793) (.lf 30250285 30689279))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15060850 15060850) (.lf 16330880 16555769)) (.spT (.lf 15052595 15052595) (.lf 16322937 16547826))) (.lf 22067050 22067050)) (.spT (.spC (.spT (.lf 15044376 15044376) (.lf 16314963 16539898)) (.spT (.lf 15036192 15036192) (.lf 16299092 16531963))) (.lf 22042959 22042959))) (.spC (.spT (.lf 27675316 27675316) (.lf 30235485 30674286)) (.spT (.lf 27645102 27645102) (.lf 30176432 30615232)))) (.spT (.spC (.spT (.spC (.spT (.lf 15028045 15028045) (.lf 16294157 16524772)) (.spT (.lf 15019932 15019932) (.lf 16286193 16508845))) (.lf 22019075 22019075)) (.spT (.spC (.spT (.lf 15011855 15011855) (.lf 16278276 16508917)) (.spT (.lf 15003813 15003813) (.lf 16278276 16493005))) (.lf 21995399 21995399))) (.spC (.spT (.lf 27615149 27615149) (.lf 30161784 30593372)) (.spT (.lf 27585455 27585455) (.lf 30132314 30563903)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩) (by decide +kernel) c4_B0d_sub_169_p0 c4_B0d_sub_169_p1) c4_B0d_sub_169_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩) (by decide +kernel) c4_B0d_sub_169_p3 c4_B0d_sub_169_p4) c4_B0d_sub_169_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩) (by decide +kernel) c4_B0d_sub_169_p6 c4_B0d_sub_169_p7) c4_B0d_sub_169_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩) (by decide +kernel) c4_B0d_sub_169_p9 c4_B0d_sub_169_p10) c4_B0d_sub_169_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15584067 15584067) (.lf 16873808 17155945)) (.spT (.lf 15573601 15573601) (.lf 16865601 17147738))) (.lf 22832253 22832253)) (.spT (.spC (.spT (.lf 15563179 15563179) (.lf 16857362 17128516)) (.spT (.lf 15552801 15552801) (.lf 16840964 17128516))) (.lf 22801704 22801704))) (.spC (.spT (.lf 28634993 28634993) (.lf 31210171 31767981)) (.spT (.lf 28596680 28596680) (.lf 31194917 31722218)))) (.spT (.spC (.spT (.spC (.spT (.lf 15542465 15542465) (.lf 16832673 17104180)) (.spT (.lf 15532173 15532173) (.lf 16824485 17095993))) (.lf 22771409 22771409)) (.spT (.spC (.spT (.lf 15521924 15521924) (.lf 16816203 17090654)) (.spT (.lf 15511717 15511717) (.lf 16799860 17074312))) (.lf 22741366 22741366))) (.spC (.spT (.lf 28558686 28558686) (.lf 31134086 31691598)) (.spT (.lf 28521007 28521007) (.lf 31103652 31630730))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15501553 15501553) (.lf 16783486 17062232)) (.spT (.lf 15491431 15491431) (.lf 16783486 17054069))) (.lf 22711574 22711574)) (.spT (.spC (.spT (.lf 15481352 15481352) (.lf 16767128 17037766)) (.spT (.lf 15471315 15471315) (.lf 16758973 17029611))) (.lf 22682029 22682029))) (.spC (.spT (.lf 28483643 28483643) (.lf 31073455 31603062)) (.spT (.lf 28446590 28446590) (.lf 31043109 31557544)))) (.spT (.spC (.spT (.spC (.spT (.lf 15461320 15461320) (.lf 16742571 17021669)) (.spT (.lf 15451366 15451366) (.lf 16734427 17005383))) (.lf 22652731 22652731)) (.spT (.spC (.spT (.lf 15441454 15441454) (.lf 16726252 16986311)) (.spT (.lf 15431584 15431584) (.lf 16709982 16986311))) (.lf 22623678 22623678))) (.spC (.spT (.lf 28409846 28409846) (.lf 30982567 31511916)) (.spT (.lf 28373408 28373408) (.lf 30967431 31481644)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15421755 15421755) (.lf 16696582 16966098)) (.spT (.lf 15411967 15411967) (.lf 16696582 16966098))) (.lf 22594867 22594867)) (.spT (.spC (.spT (.lf 15402221 15402221) (.lf 16685360 16952604)) (.spT (.lf 15392515 15392515) (.lf 16677245 16936373))) (.lf 22566297 22566297))) (.spC (.spT (.lf 28337276 28337276) (.lf 30906822 31423655)) (.spT (.lf 28301445 28301445) (.lf 30891723 31393458)))) (.spT (.spC (.spT (.spC (.spT (.lf 15382849 15382849) (.lf 16668987 16928430)) (.spT (.lf 15373225 15373225) (.lf 16652780 16912223))) (.lf 22537967 22537967)) (.spT (.spC (.spT (.lf 15363641 15363641) (.lf 16644645 16904143)) (.spT (.lf 15354097 15354097) (.lf 16636549 16896048))) (.lf 22509874 22509874))) (.spC (.spT (.lf 28265915 28265915) (.lf 30846464 31347978)) (.spT (.lf 28230682 28230682) (.lf 30816341 31317855))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15344593 15344593) (.lf 16628410 16883933)) (.spT (.lf 15335130 15335130) (.lf 16612234 16875845))) (.lf 22482017 22482017)) (.spT (.spC (.spT (.lf 15325706 15325706) (.lf 16604123 16859693)) (.spT (.lf 15316322 15316322) (.lf 16596043 16851613))) (.lf 22454394 22454394))) (.spC (.spT (.lf 28195745 28195745) (.lf 30756277 31275376)) (.spT (.lf 28161102 28161102) (.lf 30726212 31215246)))) (.spT (.spC (.spT (.spC (.spT (.lf 15306977 15306977) (.lf 16582913 16847791)) (.spT (.lf 15297672 15297672) (.lf 16582913 16831581))) (.lf 22427003 22427003)) (.spT (.spC (.spT (.lf 15288406 15288406) (.lf 16571705 16815387)) (.spT (.lf 15279180 15279180) (.lf 16555585 16815387))) (.lf 22399843 22399843))) (.spC (.spT (.lf 28126750 28126750) (.lf 30681298 31187866)) (.spT (.lf 28092687 28092687) (.lf 30666302 31142879)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15269992 15269992) (.lf 16547584 16791547)) (.spT (.lf 15260843 15260843) (.lf 16539536 16791547))) (.lf 22372913 22372913)) (.spT (.spC (.spT (.lf 15251733 15251733) (.lf 16531456 16775466)) (.spT (.lf 15242662 15242662) (.lf 16515375 16767425))) (.lf 22346209 22346209))) (.spC (.spT (.lf 28058912 28058912) (.lf 30636699 31113038)) (.spT (.lf 28025423 28025423) (.lf 30576862 31053201)))) (.spT (.spC (.spT (.spC (.spT (.lf 15233629 15233629) (.lf 16515296 16759537)) (.spT (.lf 15224634 15224634) (.lf 16499231 16743472))) (.lf 22319732 22319732)) (.spT (.spC (.spT (.lf 15215678 15215678) (.lf 16491175 16735463)) (.spT (.lf 15206760 15206760) (.lf 16483150 16727438))) (.lf 22293479 22293479))) (.spC (.spT (.lf 27992216 27992216) (.lf 30547060 31031021)) (.spT (.lf 27959291 27959291) (.lf 30517199 30986231))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15197879 15197879) (.lf 16466943 16711565)) (.spT (.lf 15189037 15189037) (.lf 16466943 16703556))) (.lf 22267449 22267449)) (.spT (.spC (.spT (.lf 15180232 15180232) (.lf 16450893 16695562)) (.spT (.lf 15171465 15171465) (.lf 16450893 16687561))) (.lf 22241640 22241640))) (.spC (.spT (.lf 27926646 27926646) (.lf 30487397 30963263)) (.spT (.lf 27894278 27894278) (.lf 30457624 30918604)))) (.spT (.spC (.spT (.spC (.spT (.lf 15162735 15162735) (.lf 16434812 16675580)) (.spT (.lf 15154042 15154042) (.lf 16434812 16667587))) (.lf 22216051 22216051)) (.spT (.spC (.spT (.lf 15145387 15145387) (.lf 16418794 16651615)) (.spT (.lf 15136768 15136768) (.lf 16410808 16643629))) (.lf 22190681 22190681))) (.spC (.spT (.lf 27862185 27862185) (.lf 30427910 30891476)) (.spT (.lf 27830367 27830367) (.lf 30383338 30846904)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15128187 15128187) (.lf 16402853 16633105)) (.spT (.lf 15119642 15119642) (.lf 16394875 16625127))) (.lf 22165527 22165527)) (.spT (.spC (.spT (.lf 15111134 15111134) (.lf 16381967 16623901)) (.spT (.lf 15102663 15102663) (.lf 16373960 16607887))) (.lf 22140588 22140588))) (.spC (.spT (.lf 27798820 27798820) (.lf 30339082 30790327)) (.spT (.lf 27767543 27767543) (.lf 30309426 30760670)))) (.spT (.spC (.spT (.spC (.spT (.lf 15094228 15094228) (.lf 16370848 16595406)) (.spT (.lf 15085829 15085829) (.lf 16354923 16595406))) (.lf 22115863 22115863)) (.spT (.spC (.spT (.lf 15077467 15077467) (.lf 16346914 16571542)) (.spT (.lf 15069140 15069140) (.lf 16346914 16571542))) (.lf 22091351 22091351))) (.spC (.spT (.lf 27736535 27736535) (.lf 30279884 30718878)) (.spT (.lf 27705793 27705793) (.lf 30250285 30689279))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15060850 15060850) (.lf 16330880 16555769)) (.spT (.lf 15052595 15052595) (.lf 16322937 16547826))) (.lf 22067050 22067050)) (.spT (.spC (.spT (.lf 15044376 15044376) (.lf 16314963 16539898)) (.spT (.lf 15036192 15036192) (.lf 16299092 16531963))) (.lf 22042959 22042959))) (.spC (.spT (.lf 27675316 27675316) (.lf 30235485 30674286)) (.spT (.lf 27645102 27645102) (.lf 30176432 30615232)))) (.spT (.spC (.spT (.spC (.spT (.lf 15028045 15028045) (.lf 16294157 16524772)) (.spT (.lf 15019932 15019932) (.lf 16286193 16508845))) (.lf 22019075 22019075)) (.spT (.spC (.spT (.lf 15011855 15011855) (.lf 16278276 16508917)) (.spT (.lf 15003813 15003813) (.lf 16278276 16493005))) (.lf 21995399 21995399))) (.spC (.spT (.lf 27615149 27615149) (.lf 30161784 30593372)) (.spT (.lf 27585455 27585455) (.lf 30132314 30563903)))))) = true) :=
  ⟨c4_B0d_sub_166, c4_B0d_sub_167, c4_B0d_sub_168, c4_B0d_sub_169⟩

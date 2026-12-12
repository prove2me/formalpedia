-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P12_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:14:10.90776+00:00
-- url     : https://prove2.me/submissions/22f8dbf9-44e8-41e5-8e11-7e97e041a18a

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

private theorem c4_B0b_sub_188_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14969358 14969358) (.lf 16306962 16416507)) (.spT (.lf 14960903 14960903) (.lf 16291022 16400567))) (.lf 21932813 21932813)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14952484 14952484) (.lf 16291022 16392631)) (.spT (.lf 14944101 14944101) (.lf 16283063 16376714))) (.lf 21908136 21908136)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27506963 27506963) (.lf 30182998 30396906)) (.spT (.lf 27476015 27476015) (.lf 30153508 30352671))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14935755 14935755) (.lf 16275144 16376834)) (.spT (.lf 14927444 14927444) (.lf 16267193 16360933))) (.lf 21883671 21883671)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14919170 14919170) (.lf 16251292 16360948)) (.spT (.lf 14910931 14910931) (.lf 16251292 16345062))) (.lf 21859416 21859416)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27445332 27445332) (.lf 30109388 30323181)) (.spT (.lf 27414913 27414913) (.lf 30079956 30293749))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14902727 14902727) (.lf 16235487 16335950)) (.spT (.lf 14894559 14894559) (.lf 16235487 16335950))) (.lf 21835370 21835370)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14886427 14886427) (.lf 16219624 16320103)) (.spT (.lf 14878329 14878329) (.lf 16203769 16304248))) (.lf 21811532 21811532)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p8 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27384756 27384756) (.lf 30036022 30249671)) (.spT (.lf 27354859 27354859) (.lf 30021342 30220311))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p9 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14870267 14870267) (.lf 16203823 16304393)) (.spT (.lf 14862239 14862239) (.lf 16203823 16288553))) (.lf 21787899 21787899)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p10 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14854247 14854247) (.lf 16187984 16280668)) (.spT (.lf 14846289 14846289) (.lf 16180076 16280668))) (.lf 21764472 21764472)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_188_p11 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27325220 27325220) (.lf 29977444 30190979)) (.spT (.lf 27295839 27295839) (.lf 29948140 30147023))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_188 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14969358 14969358) (.lf 16306962 16416507)) (.spT (.lf 14960903 14960903) (.lf 16291022 16400567))) (.lf 21932813 21932813)) (.spT (.spC (.spT (.lf 14952484 14952484) (.lf 16291022 16392631)) (.spT (.lf 14944101 14944101) (.lf 16283063 16376714))) (.lf 21908136 21908136))) (.spC (.spT (.lf 27506963 27506963) (.lf 30182998 30396906)) (.spT (.lf 27476015 27476015) (.lf 30153508 30352671)))) (.spT (.spC (.spT (.spC (.spT (.lf 14935755 14935755) (.lf 16275144 16376834)) (.spT (.lf 14927444 14927444) (.lf 16267193 16360933))) (.lf 21883671 21883671)) (.spT (.spC (.spT (.lf 14919170 14919170) (.lf 16251292 16360948)) (.spT (.lf 14910931 14910931) (.lf 16251292 16345062))) (.lf 21859416 21859416))) (.spC (.spT (.lf 27445332 27445332) (.lf 30109388 30323181)) (.spT (.lf 27414913 27414913) (.lf 30079956 30293749))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14902727 14902727) (.lf 16235487 16335950)) (.spT (.lf 14894559 14894559) (.lf 16235487 16335950))) (.lf 21835370 21835370)) (.spT (.spC (.spT (.lf 14886427 14886427) (.lf 16219624 16320103)) (.spT (.lf 14878329 14878329) (.lf 16203769 16304248))) (.lf 21811532 21811532))) (.spC (.spT (.lf 27384756 27384756) (.lf 30036022 30249671)) (.spT (.lf 27354859 27354859) (.lf 30021342 30220311)))) (.spT (.spC (.spT (.spC (.spT (.lf 14870267 14870267) (.lf 16203823 16304393)) (.spT (.lf 14862239 14862239) (.lf 16203823 16288553))) (.lf 21787899 21787899)) (.spT (.spC (.spT (.lf 14854247 14854247) (.lf 16187984 16280668)) (.spT (.lf 14846289 14846289) (.lf 16180076 16280668))) (.lf 21764472 21764472))) (.spC (.spT (.lf 27325220 27325220) (.lf 29977444 30190979)) (.spT (.lf 27295839 27295839) (.lf 29948140 30147023)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩) (by decide +kernel) c4_B0b_sub_188_p0 c4_B0b_sub_188_p1) c4_B0b_sub_188_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩) (by decide +kernel) c4_B0b_sub_188_p3 c4_B0b_sub_188_p4) c4_B0b_sub_188_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩) (by decide +kernel) c4_B0b_sub_188_p6 c4_B0b_sub_188_p7) c4_B0b_sub_188_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩) (by decide +kernel) c4_B0b_sub_188_p9 c4_B0b_sub_188_p10) c4_B0b_sub_188_p11)))

private theorem c4_B0b_sub_189_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14838366 14838366) (.lf 16171508 16266194)) (.spT (.lf 14830477 14830477) (.lf 16163608 16250393))) (.lf 21741248 21741248)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14822623 14822623) (.lf 16155747 16250455)) (.spT (.lf 14814804 14814804) (.lf 16147854 16234670))) (.lf 21718226 21718226)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27266712 27266712) (.lf 29920127 30119229)) (.spT (.lf 27237839 27237839) (.lf 29890894 30089996))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14807018 14807018) (.lf 16132069 16234758)) (.spT (.lf 14799267 14799267) (.lf 16132069 16218988))) (.lf 21695405 21695405)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14791549 14791549) (.lf 16116346 16209851)) (.spT (.lf 14783866 14783866) (.lf 16116346 16209851))) (.lf 21672784 21672784)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27209218 27209218) (.lf 29861746 30060763)) (.spT (.lf 27180848 27180848) (.lf 29832570 30031587))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14776216 14776216) (.lf 16101920 16192608)) (.spT (.lf 14768600 14768600) (.lf 16086180 16184738))) (.lf 21650360 21650360)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14761017 14761017) (.lf 16086180 16176903)) (.spT (.lf 14753468 14753468) (.lf 16078321 16176903))) (.lf 21628135 21628135)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p8 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27152726 27152726) (.lf 29788920 29990529)) (.spT (.lf 27124852 27124852) (.lf 29774360 29961410))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p9 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14745952 14745952) (.lf 16070501 16159961)) (.spT (.lf 14738470 14738470) (.lf 16070501 16159961))) (.lf 21606105 21606105)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p10 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14731021 14731021) (.lf 16054800 16144275)) (.spT (.lf 14723604 14723604) (.lf 16039106 16128581))) (.lf 21584269 21584269)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_189_p11 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27097223 27097223) (.lf 29730795 29932291)) (.spT (.lf 27069838 27069838) (.lf 29716264 29903228))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_189 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14838366 14838366) (.lf 16171508 16266194)) (.spT (.lf 14830477 14830477) (.lf 16163608 16250393))) (.lf 21741248 21741248)) (.spT (.spC (.spT (.lf 14822623 14822623) (.lf 16155747 16250455)) (.spT (.lf 14814804 14814804) (.lf 16147854 16234670))) (.lf 21718226 21718226))) (.spC (.spT (.lf 27266712 27266712) (.lf 29920127 30119229)) (.spT (.lf 27237839 27237839) (.lf 29890894 30089996)))) (.spT (.spC (.spT (.spC (.spT (.lf 14807018 14807018) (.lf 16132069 16234758)) (.spT (.lf 14799267 14799267) (.lf 16132069 16218988))) (.lf 21695405 21695405)) (.spT (.spC (.spT (.lf 14791549 14791549) (.lf 16116346 16209851)) (.spT (.lf 14783866 14783866) (.lf 16116346 16209851))) (.lf 21672784 21672784))) (.spC (.spT (.lf 27209218 27209218) (.lf 29861746 30060763)) (.spT (.lf 27180848 27180848) (.lf 29832570 30031587))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14776216 14776216) (.lf 16101920 16192608)) (.spT (.lf 14768600 14768600) (.lf 16086180 16184738))) (.lf 21650360 21650360)) (.spT (.spC (.spT (.lf 14761017 14761017) (.lf 16086180 16176903)) (.spT (.lf 14753468 14753468) (.lf 16078321 16176903))) (.lf 21628135 21628135))) (.spC (.spT (.lf 27152726 27152726) (.lf 29788920 29990529)) (.spT (.lf 27124852 27124852) (.lf 29774360 29961410)))) (.spT (.spC (.spT (.spC (.spT (.lf 14745952 14745952) (.lf 16070501 16159961)) (.spT (.lf 14738470 14738470) (.lf 16070501 16159961))) (.lf 21606105 21606105)) (.spT (.spC (.spT (.lf 14731021 14731021) (.lf 16054800 16144275)) (.spT (.lf 14723604 14723604) (.lf 16039106 16128581))) (.lf 21584269 21584269))) (.spC (.spT (.lf 27097223 27097223) (.lf 29730795 29932291)) (.spT (.lf 27069838 27069838) (.lf 29716264 29903228)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩) (by decide +kernel) c4_B0b_sub_189_p0 c4_B0b_sub_189_p1) c4_B0b_sub_189_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩) (by decide +kernel) c4_B0b_sub_189_p3 c4_B0b_sub_189_p4) c4_B0b_sub_189_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩) (by decide +kernel) c4_B0b_sub_189_p6 c4_B0b_sub_189_p7) c4_B0b_sub_189_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩) (by decide +kernel) c4_B0b_sub_189_p9 c4_B0b_sub_189_p10) c4_B0b_sub_189_p11)))

private theorem c4_B0b_sub_190_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14716221 14716221) (.lf 16037817 16131598)) (.spT (.lf 14708871 14708871) (.lf 16022140 16115920))) (.lf 21562627 21562627)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14701553 14701553) (.lf 16030036 16117325)) (.spT (.lf 14694268 14694268) (.lf 16014382 16101671))) (.lf 21541178 21541178)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27042696 27042696) (.lf 29687314 29871466)) (.spT (.lf 27015795 27015795) (.lf 29658322 29842474))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14687015 14687015) (.lf 16007867 16097519)) (.spT (.lf 14679795 14679795) (.lf 15992219 16081871))) (.lf 21519920 21519920)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14672608 14672608) (.lf 15992227 16081894)) (.spT (.lf 14665452 14665452) (.lf 15976594 16066262))) (.lf 21498851 21498851)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26989134 26989134) (.lf 29629394 29816172)) (.spT (.lf 26962711 26962711) (.lf 29600445 29772748))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14658329 14658329) (.lf 15976613 16066388)) (.spT (.lf 14651238 14651238) (.lf 15960995 16050770))) (.lf 21477972 21477972)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14644179 14644179) (.lf 15961003 16050793)) (.spT (.lf 14637152 14637152) (.lf 15945401 16035191))) (.lf 21457280 21457280)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p8 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26936525 26936525) (.lf 29571545 29743809)) (.spT (.lf 26910575 26910575) (.lf 29542653 29714917))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p9 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14630156 14630156) (.lf 15944124 16035543)) (.spT (.lf 14623192 14623192) (.lf 15944124 16019957))) (.lf 21436775 21436775)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p10 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14616260 14616260) (.lf 15928584 16020018)) (.spT (.lf 14609359 14609359) (.lf 15928584 16004448))) (.lf 21416455 21416455)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_190_p11 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26884858 26884858) (.lf 29510034 29686029)) (.spT (.lf 26859374 26859374) (.lf 29481243 29657239))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_190 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14716221 14716221) (.lf 16037817 16131598)) (.spT (.lf 14708871 14708871) (.lf 16022140 16115920))) (.lf 21562627 21562627)) (.spT (.spC (.spT (.lf 14701553 14701553) (.lf 16030036 16117325)) (.spT (.lf 14694268 14694268) (.lf 16014382 16101671))) (.lf 21541178 21541178))) (.spC (.spT (.lf 27042696 27042696) (.lf 29687314 29871466)) (.spT (.lf 27015795 27015795) (.lf 29658322 29842474)))) (.spT (.spC (.spT (.spC (.spT (.lf 14687015 14687015) (.lf 16007867 16097519)) (.spT (.lf 14679795 14679795) (.lf 15992219 16081871))) (.lf 21519920 21519920)) (.spT (.spC (.spT (.lf 14672608 14672608) (.lf 15992227 16081894)) (.spT (.lf 14665452 14665452) (.lf 15976594 16066262))) (.lf 21498851 21498851))) (.spC (.spT (.lf 26989134 26989134) (.lf 29629394 29816172)) (.spT (.lf 26962711 26962711) (.lf 29600445 29772748))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14658329 14658329) (.lf 15976613 16066388)) (.spT (.lf 14651238 14651238) (.lf 15960995 16050770))) (.lf 21477972 21477972)) (.spT (.spC (.spT (.lf 14644179 14644179) (.lf 15961003 16050793)) (.spT (.lf 14637152 14637152) (.lf 15945401 16035191))) (.lf 21457280 21457280))) (.spC (.spT (.lf 26936525 26936525) (.lf 29571545 29743809)) (.spT (.lf 26910575 26910575) (.lf 29542653 29714917)))) (.spT (.spC (.spT (.spC (.spT (.lf 14630156 14630156) (.lf 15944124 16035543)) (.spT (.lf 14623192 14623192) (.lf 15944124 16019957))) (.lf 21436775 21436775)) (.spT (.spC (.spT (.lf 14616260 14616260) (.lf 15928584 16020018)) (.spT (.lf 14609359 14609359) (.lf 15928584 16004448))) (.lf 21416455 21416455))) (.spC (.spT (.lf 26884858 26884858) (.lf 29510034 29686029)) (.spT (.lf 26859374 26859374) (.lf 29481243 29657239)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩) (by decide +kernel) c4_B0b_sub_190_p0 c4_B0b_sub_190_p1) c4_B0b_sub_190_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩) (by decide +kernel) c4_B0b_sub_190_p3 c4_B0b_sub_190_p4) c4_B0b_sub_190_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩) (by decide +kernel) c4_B0b_sub_190_p6 c4_B0b_sub_190_p7) c4_B0b_sub_190_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩) (by decide +kernel) c4_B0b_sub_190_p9 c4_B0b_sub_190_p10) c4_B0b_sub_190_p11)))

private theorem c4_B0b_sub_191_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14602490 14602490) (.lf 15913166 15996925)) (.spT (.lf 14595652 14595652) (.lf 15913166 15989147))) (.lf 21396320 21396320)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14588846 14588846) (.lf 15905426 15989208)) (.spT (.lf 14582070 14582070) (.lf 15897656 15973668))) (.lf 21376368 21376368)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26834122 26834122) (.lf 29452734 29628684)) (.spT (.lf 26809099 26809099) (.lf 29424000 29599949))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14575325 14575325) (.lf 15883425 15970874)) (.spT (.lf 14568612 14568612) (.lf 15883425 15970874))) (.lf 21356599 21356599)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14561929 14561929) (.lf 15875655 15955363)) (.spT (.lf 14555277 14555277) (.lf 15867899 15955363))) (.lf 21337010 21337010)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26784306 26784306) (.lf 29399062 29573837)) (.spT (.lf 26759739 26759739) (.lf 29384693 29545099))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14548656 14548656) (.lf 15860162 15938641)) (.spT (.lf 14542066 14542066) (.lf 15860162 15938641))) (.lf 21317602 21317602)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14535506 14535506) (.lf 15844659 15924486)) (.spT (.lf 14528976 14528976) (.lf 15836918 15924486))) (.lf 21298374 21298374)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p8 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26735399 26735399) (.lf 29356004 29516371)) (.spT (.lf 26711283 26711283) (.lf 29327322 29487689))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p9 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14522477 14522477) (.lf 15827911 15908022)) (.spT (.lf 14516008 14516008) (.lf 15827911 15908022))) (.lf 21279323 21279323)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p10 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14509569 14509569) (.lf 15820197 15900316)) (.spT (.lf 14503160 14503160) (.lf 15804733 15884851))) (.lf 21260450 21260450)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_191_p11 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26687391 26687391) (.lf 29294941 29459012)) (.spT (.lf 26663721 26663721) (.lf 29280650 29444722))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_191 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14602490 14602490) (.lf 15913166 15996925)) (.spT (.lf 14595652 14595652) (.lf 15913166 15989147))) (.lf 21396320 21396320)) (.spT (.spC (.spT (.lf 14588846 14588846) (.lf 15905426 15989208)) (.spT (.lf 14582070 14582070) (.lf 15897656 15973668))) (.lf 21376368 21376368))) (.spC (.spT (.lf 26834122 26834122) (.lf 29452734 29628684)) (.spT (.lf 26809099 26809099) (.lf 29424000 29599949)))) (.spT (.spC (.spT (.spC (.spT (.lf 14575325 14575325) (.lf 15883425 15970874)) (.spT (.lf 14568612 14568612) (.lf 15883425 15970874))) (.lf 21356599 21356599)) (.spT (.spC (.spT (.lf 14561929 14561929) (.lf 15875655 15955363)) (.spT (.lf 14555277 14555277) (.lf 15867899 15955363))) (.lf 21337010 21337010))) (.spC (.spT (.lf 26784306 26784306) (.lf 29399062 29573837)) (.spT (.lf 26759739 26759739) (.lf 29384693 29545099))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14548656 14548656) (.lf 15860162 15938641)) (.spT (.lf 14542066 14542066) (.lf 15860162 15938641))) (.lf 21317602 21317602)) (.spT (.spC (.spT (.lf 14535506 14535506) (.lf 15844659 15924486)) (.spT (.lf 14528976 14528976) (.lf 15836918 15924486))) (.lf 21298374 21298374))) (.spC (.spT (.lf 26735399 26735399) (.lf 29356004 29516371)) (.spT (.lf 26711283 26711283) (.lf 29327322 29487689)))) (.spT (.spC (.spT (.spC (.spT (.lf 14522477 14522477) (.lf 15827911 15908022)) (.spT (.lf 14516008 14516008) (.lf 15827911 15908022))) (.lf 21279323 21279323)) (.spT (.spC (.spT (.lf 14509569 14509569) (.lf 15820197 15900316)) (.spT (.lf 14503160 14503160) (.lf 15804733 15884851))) (.lf 21260450 21260450))) (.spC (.spT (.lf 26687391 26687391) (.lf 29294941 29459012)) (.spT (.lf 26663721 26663721) (.lf 29280650 29444722)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩) (by decide +kernel) c4_B0b_sub_191_p0 c4_B0b_sub_191_p1) c4_B0b_sub_191_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩) (by decide +kernel) c4_B0b_sub_191_p3 c4_B0b_sub_191_p4) c4_B0b_sub_191_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩) (by decide +kernel) c4_B0b_sub_191_p6 c4_B0b_sub_191_p7) c4_B0b_sub_191_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩) (by decide +kernel) c4_B0b_sub_191_p9 c4_B0b_sub_191_p10) c4_B0b_sub_191_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14969358 14969358) (.lf 16306962 16416507)) (.spT (.lf 14960903 14960903) (.lf 16291022 16400567))) (.lf 21932813 21932813)) (.spT (.spC (.spT (.lf 14952484 14952484) (.lf 16291022 16392631)) (.spT (.lf 14944101 14944101) (.lf 16283063 16376714))) (.lf 21908136 21908136))) (.spC (.spT (.lf 27506963 27506963) (.lf 30182998 30396906)) (.spT (.lf 27476015 27476015) (.lf 30153508 30352671)))) (.spT (.spC (.spT (.spC (.spT (.lf 14935755 14935755) (.lf 16275144 16376834)) (.spT (.lf 14927444 14927444) (.lf 16267193 16360933))) (.lf 21883671 21883671)) (.spT (.spC (.spT (.lf 14919170 14919170) (.lf 16251292 16360948)) (.spT (.lf 14910931 14910931) (.lf 16251292 16345062))) (.lf 21859416 21859416))) (.spC (.spT (.lf 27445332 27445332) (.lf 30109388 30323181)) (.spT (.lf 27414913 27414913) (.lf 30079956 30293749))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14902727 14902727) (.lf 16235487 16335950)) (.spT (.lf 14894559 14894559) (.lf 16235487 16335950))) (.lf 21835370 21835370)) (.spT (.spC (.spT (.lf 14886427 14886427) (.lf 16219624 16320103)) (.spT (.lf 14878329 14878329) (.lf 16203769 16304248))) (.lf 21811532 21811532))) (.spC (.spT (.lf 27384756 27384756) (.lf 30036022 30249671)) (.spT (.lf 27354859 27354859) (.lf 30021342 30220311)))) (.spT (.spC (.spT (.spC (.spT (.lf 14870267 14870267) (.lf 16203823 16304393)) (.spT (.lf 14862239 14862239) (.lf 16203823 16288553))) (.lf 21787899 21787899)) (.spT (.spC (.spT (.lf 14854247 14854247) (.lf 16187984 16280668)) (.spT (.lf 14846289 14846289) (.lf 16180076 16280668))) (.lf 21764472 21764472))) (.spC (.spT (.lf 27325220 27325220) (.lf 29977444 30190979)) (.spT (.lf 27295839 27295839) (.lf 29948140 30147023)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14838366 14838366) (.lf 16171508 16266194)) (.spT (.lf 14830477 14830477) (.lf 16163608 16250393))) (.lf 21741248 21741248)) (.spT (.spC (.spT (.lf 14822623 14822623) (.lf 16155747 16250455)) (.spT (.lf 14814804 14814804) (.lf 16147854 16234670))) (.lf 21718226 21718226))) (.spC (.spT (.lf 27266712 27266712) (.lf 29920127 30119229)) (.spT (.lf 27237839 27237839) (.lf 29890894 30089996)))) (.spT (.spC (.spT (.spC (.spT (.lf 14807018 14807018) (.lf 16132069 16234758)) (.spT (.lf 14799267 14799267) (.lf 16132069 16218988))) (.lf 21695405 21695405)) (.spT (.spC (.spT (.lf 14791549 14791549) (.lf 16116346 16209851)) (.spT (.lf 14783866 14783866) (.lf 16116346 16209851))) (.lf 21672784 21672784))) (.spC (.spT (.lf 27209218 27209218) (.lf 29861746 30060763)) (.spT (.lf 27180848 27180848) (.lf 29832570 30031587))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14776216 14776216) (.lf 16101920 16192608)) (.spT (.lf 14768600 14768600) (.lf 16086180 16184738))) (.lf 21650360 21650360)) (.spT (.spC (.spT (.lf 14761017 14761017) (.lf 16086180 16176903)) (.spT (.lf 14753468 14753468) (.lf 16078321 16176903))) (.lf 21628135 21628135))) (.spC (.spT (.lf 27152726 27152726) (.lf 29788920 29990529)) (.spT (.lf 27124852 27124852) (.lf 29774360 29961410)))) (.spT (.spC (.spT (.spC (.spT (.lf 14745952 14745952) (.lf 16070501 16159961)) (.spT (.lf 14738470 14738470) (.lf 16070501 16159961))) (.lf 21606105 21606105)) (.spT (.spC (.spT (.lf 14731021 14731021) (.lf 16054800 16144275)) (.spT (.lf 14723604 14723604) (.lf 16039106 16128581))) (.lf 21584269 21584269))) (.spC (.spT (.lf 27097223 27097223) (.lf 29730795 29932291)) (.spT (.lf 27069838 27069838) (.lf 29716264 29903228)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14716221 14716221) (.lf 16037817 16131598)) (.spT (.lf 14708871 14708871) (.lf 16022140 16115920))) (.lf 21562627 21562627)) (.spT (.spC (.spT (.lf 14701553 14701553) (.lf 16030036 16117325)) (.spT (.lf 14694268 14694268) (.lf 16014382 16101671))) (.lf 21541178 21541178))) (.spC (.spT (.lf 27042696 27042696) (.lf 29687314 29871466)) (.spT (.lf 27015795 27015795) (.lf 29658322 29842474)))) (.spT (.spC (.spT (.spC (.spT (.lf 14687015 14687015) (.lf 16007867 16097519)) (.spT (.lf 14679795 14679795) (.lf 15992219 16081871))) (.lf 21519920 21519920)) (.spT (.spC (.spT (.lf 14672608 14672608) (.lf 15992227 16081894)) (.spT (.lf 14665452 14665452) (.lf 15976594 16066262))) (.lf 21498851 21498851))) (.spC (.spT (.lf 26989134 26989134) (.lf 29629394 29816172)) (.spT (.lf 26962711 26962711) (.lf 29600445 29772748))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14658329 14658329) (.lf 15976613 16066388)) (.spT (.lf 14651238 14651238) (.lf 15960995 16050770))) (.lf 21477972 21477972)) (.spT (.spC (.spT (.lf 14644179 14644179) (.lf 15961003 16050793)) (.spT (.lf 14637152 14637152) (.lf 15945401 16035191))) (.lf 21457280 21457280))) (.spC (.spT (.lf 26936525 26936525) (.lf 29571545 29743809)) (.spT (.lf 26910575 26910575) (.lf 29542653 29714917)))) (.spT (.spC (.spT (.spC (.spT (.lf 14630156 14630156) (.lf 15944124 16035543)) (.spT (.lf 14623192 14623192) (.lf 15944124 16019957))) (.lf 21436775 21436775)) (.spT (.spC (.spT (.lf 14616260 14616260) (.lf 15928584 16020018)) (.spT (.lf 14609359 14609359) (.lf 15928584 16004448))) (.lf 21416455 21416455))) (.spC (.spT (.lf 26884858 26884858) (.lf 29510034 29686029)) (.spT (.lf 26859374 26859374) (.lf 29481243 29657239)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14602490 14602490) (.lf 15913166 15996925)) (.spT (.lf 14595652 14595652) (.lf 15913166 15989147))) (.lf 21396320 21396320)) (.spT (.spC (.spT (.lf 14588846 14588846) (.lf 15905426 15989208)) (.spT (.lf 14582070 14582070) (.lf 15897656 15973668))) (.lf 21376368 21376368))) (.spC (.spT (.lf 26834122 26834122) (.lf 29452734 29628684)) (.spT (.lf 26809099 26809099) (.lf 29424000 29599949)))) (.spT (.spC (.spT (.spC (.spT (.lf 14575325 14575325) (.lf 15883425 15970874)) (.spT (.lf 14568612 14568612) (.lf 15883425 15970874))) (.lf 21356599 21356599)) (.spT (.spC (.spT (.lf 14561929 14561929) (.lf 15875655 15955363)) (.spT (.lf 14555277 14555277) (.lf 15867899 15955363))) (.lf 21337010 21337010))) (.spC (.spT (.lf 26784306 26784306) (.lf 29399062 29573837)) (.spT (.lf 26759739 26759739) (.lf 29384693 29545099))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14548656 14548656) (.lf 15860162 15938641)) (.spT (.lf 14542066 14542066) (.lf 15860162 15938641))) (.lf 21317602 21317602)) (.spT (.spC (.spT (.lf 14535506 14535506) (.lf 15844659 15924486)) (.spT (.lf 14528976 14528976) (.lf 15836918 15924486))) (.lf 21298374 21298374))) (.spC (.spT (.lf 26735399 26735399) (.lf 29356004 29516371)) (.spT (.lf 26711283 26711283) (.lf 29327322 29487689)))) (.spT (.spC (.spT (.spC (.spT (.lf 14522477 14522477) (.lf 15827911 15908022)) (.spT (.lf 14516008 14516008) (.lf 15827911 15908022))) (.lf 21279323 21279323)) (.spT (.spC (.spT (.lf 14509569 14509569) (.lf 15820197 15900316)) (.spT (.lf 14503160 14503160) (.lf 15804733 15884851))) (.lf 21260450 21260450))) (.spC (.spT (.lf 26687391 26687391) (.lf 29294941 29459012)) (.spT (.lf 26663721 26663721) (.lf 29280650 29444722)))))) = true) :=
  ⟨c4_B0b_sub_188, c4_B0b_sub_189, c4_B0b_sub_190, c4_B0b_sub_191⟩

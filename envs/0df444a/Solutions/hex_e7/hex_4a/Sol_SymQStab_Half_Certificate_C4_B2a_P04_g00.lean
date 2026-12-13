-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:50.704399+00:00
-- url     : https://prove2.me/submissions/2be6bc8f-1eaa-42a5-a58a-290bb3e127b8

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

private theorem c4_B2a_sub_77_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11070939 11070939) (.lf 11618511 12964055)) (.spT (.lf 11054264 11054264) (.lf 11607143 12947002))) (.lf 17570104 17570104)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11037664 11037664) (.lf 11595841 12928224)) (.spT (.lf 11021140 11021140) (.lf 11578821 12911205))) (.lf 17534047 17534047)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22776114 22776114) (.lf 23823519 26610345)) (.spT (.lf 22737771 22737771) (.lf 23800276 26575481))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11004690 11004690) (.lf 11561902 12889819)) (.spT (.lf 10988314 10988314) (.lf 11550583 12872841))) (.lf 17498356 17498356)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10972012 10972012) (.lf 11533672 12855307)) (.spT (.lf 10955783 10955783) (.lf 11522375 12838362))) (.lf 17463025 17463025)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22699847 22699847) (.lf 23753791 26522543)) (.spT (.lf 22662334 22662334) (.lf 23719047 26476217))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10939627 10939627) (.lf 11505535 12820644)) (.spT (.lf 10923543 10923543) (.lf 11482997 12798106))) (.lf 17428049 17428049)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10907531 10907531) (.lf 11471794 12781830)) (.spT (.lf 10891591 10891591) (.lf 11449301 12764960))) (.lf 17393425 17393425)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22625228 22625228) (.lf 23684222 26441781)) (.spT (.lf 22588523 22588523) (.lf 23649596 26395613))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10875721 10875721) (.lf 11443825 12748997)) (.spT (.lf 10859922 10859922) (.lf 11426988 12726547))) (.lf 17359147 17359147)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10844192 10844192) (.lf 11417731 12715989)) (.spT (.lf 10828532 10828532) (.lf 11406581 12693689))) (.lf 17325211 17325211)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_77_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22552215 22552215) (.lf 23626445 26352452)) (.spT (.lf 22516297 22516297) (.lf 23591920 26317927))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_77 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11070939 11070939) (.lf 11618511 12964055)) (.spT (.lf 11054264 11054264) (.lf 11607143 12947002))) (.lf 17570104 17570104)) (.spT (.spC (.spT (.lf 11037664 11037664) (.lf 11595841 12928224)) (.spT (.lf 11021140 11021140) (.lf 11578821 12911205))) (.lf 17534047 17534047))) (.spC (.spT (.lf 22776114 22776114) (.lf 23823519 26610345)) (.spT (.lf 22737771 22737771) (.lf 23800276 26575481)))) (.spT (.spC (.spT (.spC (.spT (.lf 11004690 11004690) (.lf 11561902 12889819)) (.spT (.lf 10988314 10988314) (.lf 11550583 12872841))) (.lf 17498356 17498356)) (.spT (.spC (.spT (.lf 10972012 10972012) (.lf 11533672 12855307)) (.spT (.lf 10955783 10955783) (.lf 11522375 12838362))) (.lf 17463025 17463025))) (.spC (.spT (.lf 22699847 22699847) (.lf 23753791 26522543)) (.spT (.lf 22662334 22662334) (.lf 23719047 26476217))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10939627 10939627) (.lf 11505535 12820644)) (.spT (.lf 10923543 10923543) (.lf 11482997 12798106))) (.lf 17428049 17428049)) (.spT (.spC (.spT (.lf 10907531 10907531) (.lf 11471794 12781830)) (.spT (.lf 10891591 10891591) (.lf 11449301 12764960))) (.lf 17393425 17393425))) (.spC (.spT (.lf 22625228 22625228) (.lf 23684222 26441781)) (.spT (.lf 22588523 22588523) (.lf 23649596 26395613)))) (.spT (.spC (.spT (.spC (.spT (.lf 10875721 10875721) (.lf 11443825 12748997)) (.spT (.lf 10859922 10859922) (.lf 11426988 12726547))) (.lf 17359147 17359147)) (.spT (.spC (.spT (.lf 10844192 10844192) (.lf 11417731 12715989)) (.spT (.lf 10828532 10828532) (.lf 11406581 12693689))) (.lf 17325211 17325211))) (.spC (.spT (.lf 22552215 22552215) (.lf 23626445 26352452)) (.spT (.lf 22516297 22516297) (.lf 23591920 26317927)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩) (by decide +kernel) c4_B2a_sub_77_p0 c4_B2a_sub_77_p1) c4_B2a_sub_77_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩) (by decide +kernel) c4_B2a_sub_77_p3 c4_B2a_sub_77_p4) c4_B2a_sub_77_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩) (by decide +kernel) c4_B2a_sub_77_p6 c4_B2a_sub_77_p7) c4_B2a_sub_77_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩) (by decide +kernel) c4_B2a_sub_77_p9 c4_B2a_sub_77_p10) c4_B2a_sub_77_p11)))

private theorem c4_B2a_sub_78_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10812941 10812941) (.lf 11392631 12674738)) (.spT (.lf 10797419 10797419) (.lf 11370488 12663667))) (.lf 17291613 17291613)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10781965 10781965) (.lf 11355897 12644380)) (.spT (.lf 10766578 10766578) (.lf 11344753 12622092))) (.lf 17258348 17258348)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22480766 22480766) (.lf 23560053 26278268)) (.spT (.lf 22445615 22445615) (.lf 23525642 26232386))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10751259 10751259) (.lf 11330191 12609457)) (.spT (.lf 10736007 10736007) (.lf 11319115 12598382))) (.lf 17225412 17225412)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10720821 10720821) (.lf 11303929 12573058)) (.spT (.lf 10705702 10705702) (.lf 11292922 12562052))) (.lf 17192801 17192801)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22410841 22410841) (.lf 23491164 26191804)) (.spT (.lf 22376438 22376438) (.lf 23468291 26146057))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10690647 10690647) (.lf 11280483 12542948)) (.spT (.lf 10675659 10675659) (.lf 11258430 12520895))) (.lf 17160510 17160510)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10660734 10660734) (.lf 11247338 12506464)) (.spT (.lf 10645875 10645875) (.lf 11236333 12495459))) (.lf 17128537 17128537)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22342403 22342403) (.lf 23430290 26113545)) (.spT (.lf 22308729 22308729) (.lf 23407364 26067693))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10631079 10631079) (.lf 11223315 12476347)) (.spT (.lf 10616347 10616347) (.lf 11212376 12465408))) (.lf 17096876 17096876)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10601678 10601678) (.lf 11201501 12446840)) (.spT (.lf 10587071 10587071) (.lf 11185125 12430464))) (.lf 17065524 17065524)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_78_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22275413 22275413) (.lf 23373143 26027848)) (.spT (.lf 22242450 22242450) (.lf 23350273 26004978))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_78 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10812941 10812941) (.lf 11392631 12674738)) (.spT (.lf 10797419 10797419) (.lf 11370488 12663667))) (.lf 17291613 17291613)) (.spT (.spC (.spT (.lf 10781965 10781965) (.lf 11355897 12644380)) (.spT (.lf 10766578 10766578) (.lf 11344753 12622092))) (.lf 17258348 17258348))) (.spC (.spT (.lf 22480766 22480766) (.lf 23560053 26278268)) (.spT (.lf 22445615 22445615) (.lf 23525642 26232386)))) (.spT (.spC (.spT (.spC (.spT (.lf 10751259 10751259) (.lf 11330191 12609457)) (.spT (.lf 10736007 10736007) (.lf 11319115 12598382))) (.lf 17225412 17225412)) (.spT (.spC (.spT (.lf 10720821 10720821) (.lf 11303929 12573058)) (.spT (.lf 10705702 10705702) (.lf 11292922 12562052))) (.lf 17192801 17192801))) (.spC (.spT (.lf 22410841 22410841) (.lf 23491164 26191804)) (.spT (.lf 22376438 22376438) (.lf 23468291 26146057))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10690647 10690647) (.lf 11280483 12542948)) (.spT (.lf 10675659 10675659) (.lf 11258430 12520895))) (.lf 17160510 17160510)) (.spT (.spC (.spT (.lf 10660734 10660734) (.lf 11247338 12506464)) (.spT (.lf 10645875 10645875) (.lf 11236333 12495459))) (.lf 17128537 17128537))) (.spC (.spT (.lf 22342403 22342403) (.lf 23430290 26113545)) (.spT (.lf 22308729 22308729) (.lf 23407364 26067693)))) (.spT (.spC (.spT (.spC (.spT (.lf 10631079 10631079) (.lf 11223315 12476347)) (.spT (.lf 10616347 10616347) (.lf 11212376 12465408))) (.lf 17096876 17096876)) (.spT (.spC (.spT (.lf 10601678 10601678) (.lf 11201501 12446840)) (.spT (.lf 10587071 10587071) (.lf 11185125 12430464))) (.lf 17065524 17065524))) (.spC (.spT (.lf 22275413 22275413) (.lf 23373143 26027848)) (.spT (.lf 22242450 22242450) (.lf 23350273 26004978)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩) (by decide +kernel) c4_B2a_sub_78_p0 c4_B2a_sub_78_p1) c4_B2a_sub_78_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩) (by decide +kernel) c4_B2a_sub_78_p3 c4_B2a_sub_78_p4) c4_B2a_sub_78_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩) (by decide +kernel) c4_B2a_sub_78_p6 c4_B2a_sub_78_p7) c4_B2a_sub_78_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩) (by decide +kernel) c4_B2a_sub_78_p9 c4_B2a_sub_78_p10) c4_B2a_sub_78_p11)))

private theorem c4_B2a_sub_79_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10572528 10572528) (.lf 11174155 12413026)) (.spT (.lf 10558046 10558046) (.lf 11152373 12396689))) (.lf 17034477 17034477)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10543626 10543626) (.lf 11152416 12385209)) (.spT (.lf 10529267 10529267) (.lf 11130676 12363469))) (.lf 17003731 17003731)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22209835 22209835) (.lf 23316194 25959890)) (.spT (.lf 22177566 22177566) (.lf 23293402 25914306))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10514969 10514969) (.lf 11114350 12348380)) (.spT (.lf 10500731 10500731) (.lf 11103497 12337527))) (.lf 16973283 16973283)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10486554 10486554) (.lf 11087295 12316552)) (.spT (.lf 10472436 10472436) (.lf 11076468 12300311))) (.lf 16943130 16943130)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22145636 22145636) (.lf 23259325 25883634)) (.spT (.lf 22114043 22114043) (.lf 23236589 25849529))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10458378 10458378) (.lf 11065648 12284770)) (.spT (.lf 10444379 10444379) (.lf 11054842 12268560))) (.lf 16913266 16913266)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10430438 10430438) (.lf 11038685 12255987)) (.spT (.lf 10416556 10416556) (.lf 11027900 12239809))) (.lf 16883689 16883689)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22082782 22082782) (.lf 23202633 25808279)) (.spT (.lf 22051849 22051849) (.lf 23179975 25774290))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10402732 10402732) (.lf 11017130 12226034)) (.spT (.lf 10388965 10388965) (.lf 11000976 12204495))) (.lf 16854396 16854396)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10375256 10375256) (.lf 10990259 12193268)) (.spT (.lf 10361604 10361604) (.lf 10979516 12177153))) (.lf 16825383 16825383)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_79_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22021240 22021240) (.lf 23157343 25732431)) (.spT (.lf 21990951 21990951) (.lf 23123438 25698526))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_79 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10572528 10572528) (.lf 11174155 12413026)) (.spT (.lf 10558046 10558046) (.lf 11152373 12396689))) (.lf 17034477 17034477)) (.spT (.spC (.spT (.lf 10543626 10543626) (.lf 11152416 12385209)) (.spT (.lf 10529267 10529267) (.lf 11130676 12363469))) (.lf 17003731 17003731))) (.spC (.spT (.lf 22209835 22209835) (.lf 23316194 25959890)) (.spT (.lf 22177566 22177566) (.lf 23293402 25914306)))) (.spT (.spC (.spT (.spC (.spT (.lf 10514969 10514969) (.lf 11114350 12348380)) (.spT (.lf 10500731 10500731) (.lf 11103497 12337527))) (.lf 16973283 16973283)) (.spT (.spC (.spT (.lf 10486554 10486554) (.lf 11087295 12316552)) (.spT (.lf 10472436 10472436) (.lf 11076468 12300311))) (.lf 16943130 16943130))) (.spC (.spT (.lf 22145636 22145636) (.lf 23259325 25883634)) (.spT (.lf 22114043 22114043) (.lf 23236589 25849529))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10458378 10458378) (.lf 11065648 12284770)) (.spT (.lf 10444379 10444379) (.lf 11054842 12268560))) (.lf 16913266 16913266)) (.spT (.spC (.spT (.lf 10430438 10430438) (.lf 11038685 12255987)) (.spT (.lf 10416556 10416556) (.lf 11027900 12239809))) (.lf 16883689 16883689))) (.spC (.spT (.lf 22082782 22082782) (.lf 23202633 25808279)) (.spT (.lf 22051849 22051849) (.lf 23179975 25774290)))) (.spT (.spC (.spT (.spC (.spT (.lf 10402732 10402732) (.lf 11017130 12226034)) (.spT (.lf 10388965 10388965) (.lf 11000976 12204495))) (.lf 16854396 16854396)) (.spT (.spC (.spT (.lf 10375256 10375256) (.lf 10990259 12193268)) (.spT (.lf 10361604 10361604) (.lf 10979516 12177153))) (.lf 16825383 16825383))) (.spC (.spT (.lf 22021240 22021240) (.lf 23157343 25732431)) (.spT (.lf 21990951 21990951) (.lf 23123438 25698526)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩) (by decide +kernel) c4_B2a_sub_79_p0 c4_B2a_sub_79_p1) c4_B2a_sub_79_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩) (by decide +kernel) c4_B2a_sub_79_p3 c4_B2a_sub_79_p4) c4_B2a_sub_79_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩) (by decide +kernel) c4_B2a_sub_79_p6 c4_B2a_sub_79_p7) c4_B2a_sub_79_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩) (by decide +kernel) c4_B2a_sub_79_p9 c4_B2a_sub_79_p10) c4_B2a_sub_79_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11070939 11070939) (.lf 11618511 12964055)) (.spT (.lf 11054264 11054264) (.lf 11607143 12947002))) (.lf 17570104 17570104)) (.spT (.spC (.spT (.lf 11037664 11037664) (.lf 11595841 12928224)) (.spT (.lf 11021140 11021140) (.lf 11578821 12911205))) (.lf 17534047 17534047))) (.spC (.spT (.lf 22776114 22776114) (.lf 23823519 26610345)) (.spT (.lf 22737771 22737771) (.lf 23800276 26575481)))) (.spT (.spC (.spT (.spC (.spT (.lf 11004690 11004690) (.lf 11561902 12889819)) (.spT (.lf 10988314 10988314) (.lf 11550583 12872841))) (.lf 17498356 17498356)) (.spT (.spC (.spT (.lf 10972012 10972012) (.lf 11533672 12855307)) (.spT (.lf 10955783 10955783) (.lf 11522375 12838362))) (.lf 17463025 17463025))) (.spC (.spT (.lf 22699847 22699847) (.lf 23753791 26522543)) (.spT (.lf 22662334 22662334) (.lf 23719047 26476217))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10939627 10939627) (.lf 11505535 12820644)) (.spT (.lf 10923543 10923543) (.lf 11482997 12798106))) (.lf 17428049 17428049)) (.spT (.spC (.spT (.lf 10907531 10907531) (.lf 11471794 12781830)) (.spT (.lf 10891591 10891591) (.lf 11449301 12764960))) (.lf 17393425 17393425))) (.spC (.spT (.lf 22625228 22625228) (.lf 23684222 26441781)) (.spT (.lf 22588523 22588523) (.lf 23649596 26395613)))) (.spT (.spC (.spT (.spC (.spT (.lf 10875721 10875721) (.lf 11443825 12748997)) (.spT (.lf 10859922 10859922) (.lf 11426988 12726547))) (.lf 17359147 17359147)) (.spT (.spC (.spT (.lf 10844192 10844192) (.lf 11417731 12715989)) (.spT (.lf 10828532 10828532) (.lf 11406581 12693689))) (.lf 17325211 17325211))) (.spC (.spT (.lf 22552215 22552215) (.lf 23626445 26352452)) (.spT (.lf 22516297 22516297) (.lf 23591920 26317927)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10812941 10812941) (.lf 11392631 12674738)) (.spT (.lf 10797419 10797419) (.lf 11370488 12663667))) (.lf 17291613 17291613)) (.spT (.spC (.spT (.lf 10781965 10781965) (.lf 11355897 12644380)) (.spT (.lf 10766578 10766578) (.lf 11344753 12622092))) (.lf 17258348 17258348))) (.spC (.spT (.lf 22480766 22480766) (.lf 23560053 26278268)) (.spT (.lf 22445615 22445615) (.lf 23525642 26232386)))) (.spT (.spC (.spT (.spC (.spT (.lf 10751259 10751259) (.lf 11330191 12609457)) (.spT (.lf 10736007 10736007) (.lf 11319115 12598382))) (.lf 17225412 17225412)) (.spT (.spC (.spT (.lf 10720821 10720821) (.lf 11303929 12573058)) (.spT (.lf 10705702 10705702) (.lf 11292922 12562052))) (.lf 17192801 17192801))) (.spC (.spT (.lf 22410841 22410841) (.lf 23491164 26191804)) (.spT (.lf 22376438 22376438) (.lf 23468291 26146057))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10690647 10690647) (.lf 11280483 12542948)) (.spT (.lf 10675659 10675659) (.lf 11258430 12520895))) (.lf 17160510 17160510)) (.spT (.spC (.spT (.lf 10660734 10660734) (.lf 11247338 12506464)) (.spT (.lf 10645875 10645875) (.lf 11236333 12495459))) (.lf 17128537 17128537))) (.spC (.spT (.lf 22342403 22342403) (.lf 23430290 26113545)) (.spT (.lf 22308729 22308729) (.lf 23407364 26067693)))) (.spT (.spC (.spT (.spC (.spT (.lf 10631079 10631079) (.lf 11223315 12476347)) (.spT (.lf 10616347 10616347) (.lf 11212376 12465408))) (.lf 17096876 17096876)) (.spT (.spC (.spT (.lf 10601678 10601678) (.lf 11201501 12446840)) (.spT (.lf 10587071 10587071) (.lf 11185125 12430464))) (.lf 17065524 17065524))) (.spC (.spT (.lf 22275413 22275413) (.lf 23373143 26027848)) (.spT (.lf 22242450 22242450) (.lf 23350273 26004978)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10572528 10572528) (.lf 11174155 12413026)) (.spT (.lf 10558046 10558046) (.lf 11152373 12396689))) (.lf 17034477 17034477)) (.spT (.spC (.spT (.lf 10543626 10543626) (.lf 11152416 12385209)) (.spT (.lf 10529267 10529267) (.lf 11130676 12363469))) (.lf 17003731 17003731))) (.spC (.spT (.lf 22209835 22209835) (.lf 23316194 25959890)) (.spT (.lf 22177566 22177566) (.lf 23293402 25914306)))) (.spT (.spC (.spT (.spC (.spT (.lf 10514969 10514969) (.lf 11114350 12348380)) (.spT (.lf 10500731 10500731) (.lf 11103497 12337527))) (.lf 16973283 16973283)) (.spT (.spC (.spT (.lf 10486554 10486554) (.lf 11087295 12316552)) (.spT (.lf 10472436 10472436) (.lf 11076468 12300311))) (.lf 16943130 16943130))) (.spC (.spT (.lf 22145636 22145636) (.lf 23259325 25883634)) (.spT (.lf 22114043 22114043) (.lf 23236589 25849529))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10458378 10458378) (.lf 11065648 12284770)) (.spT (.lf 10444379 10444379) (.lf 11054842 12268560))) (.lf 16913266 16913266)) (.spT (.spC (.spT (.lf 10430438 10430438) (.lf 11038685 12255987)) (.spT (.lf 10416556 10416556) (.lf 11027900 12239809))) (.lf 16883689 16883689))) (.spC (.spT (.lf 22082782 22082782) (.lf 23202633 25808279)) (.spT (.lf 22051849 22051849) (.lf 23179975 25774290)))) (.spT (.spC (.spT (.spC (.spT (.lf 10402732 10402732) (.lf 11017130 12226034)) (.spT (.lf 10388965 10388965) (.lf 11000976 12204495))) (.lf 16854396 16854396)) (.spT (.spC (.spT (.lf 10375256 10375256) (.lf 10990259 12193268)) (.spT (.lf 10361604 10361604) (.lf 10979516 12177153))) (.lf 16825383 16825383))) (.spC (.spT (.lf 22021240 22021240) (.lf 23157343 25732431)) (.spT (.lf 21990951 21990951) (.lf 23123438 25698526)))))) = true) :=
  ⟨c4_B2a_sub_77, c4_B2a_sub_78, c4_B2a_sub_79⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P12_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:34:42.268293+00:00
-- url     : https://prove2.me/submissions/e0d9cbcc-2554-4862-94f6-9360b1ecd841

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_184_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14487511 14487511) (.lf 15825029 15895640)) (.spT (.lf 14477373 14477373) (.lf 15817309 15887921))) (.lf 21364429 21364429)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14467282 14467282) (.lf 15809545 15885240)) (.spT (.lf 14457238 14457238) (.lf 15801833 15869816))) (.lf 21352378 21352378)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26870024 26870024) (.lf 29557316 29703906)) (.spT (.lf 26864477 26864477) (.lf 29528508 29703906))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14447241 14447241) (.lf 15794121 15860172)) (.spT (.lf 14437290 14437290) (.lf 15778704 15852464))) (.lf 21340545 21340545)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14427386 14427386) (.lf 15770951 15844718)) (.spT (.lf 14417528 14417528) (.lf 15770951 15837017))) (.lf 21328927 21328927)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26859172 26859172) (.lf 29542891 29689467)) (.spT (.lf 26854108 26854108) (.lf 29542891 29689467))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14407716 14407716) (.lf 15755557 15821674)) (.spT (.lf 14397949 14397949) (.lf 15740171 15813981))) (.lf 21317524 21317524)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14388228 14388228) (.lf 15740171 15808617)) (.spT (.lf 14378552 14378552) (.lf 15724784 15793231))) (.lf 21306334 21306334)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p8 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26849282 26849282) (.lf 29535904 29696973)) (.spT (.lf 26844693 26844693) (.lf 29535904 29682544))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p9 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14368922 14368922) (.lf 15722086 15790748)) (.spT (.lf 14359336 14359336) (.lf 15714401 15783063))) (.lf 21295354 21295354)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p10 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14349795 14349795) (.lf 15699063 15767738)) (.spT (.lf 14340299 14340299) (.lf 15691386 15760061))) (.lf 21284585 21284585)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_184_p11 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26840339 26840339) (.lf 29535904 29682530)) (.spT (.lf 26836219 26836219) (.lf 29535904 29682530))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_184 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14487511 14487511) (.lf 15825029 15895640)) (.spT (.lf 14477373 14477373) (.lf 15817309 15887921))) (.lf 21364429 21364429)) (.spT (.spC (.spT (.lf 14467282 14467282) (.lf 15809545 15885240)) (.spT (.lf 14457238 14457238) (.lf 15801833 15869816))) (.lf 21352378 21352378))) (.spC (.spT (.lf 26870024 26870024) (.lf 29557316 29703906)) (.spT (.lf 26864477 26864477) (.lf 29528508 29703906)))) (.spT (.spC (.spT (.spC (.spT (.lf 14447241 14447241) (.lf 15794121 15860172)) (.spT (.lf 14437290 14437290) (.lf 15778704 15852464))) (.lf 21340545 21340545)) (.spT (.spC (.spT (.lf 14427386 14427386) (.lf 15770951 15844718)) (.spT (.lf 14417528 14417528) (.lf 15770951 15837017))) (.lf 21328927 21328927))) (.spC (.spT (.lf 26859172 26859172) (.lf 29542891 29689467)) (.spT (.lf 26854108 26854108) (.lf 29542891 29689467))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14407716 14407716) (.lf 15755557 15821674)) (.spT (.lf 14397949 14397949) (.lf 15740171 15813981))) (.lf 21317524 21317524)) (.spT (.spC (.spT (.lf 14388228 14388228) (.lf 15740171 15808617)) (.spT (.lf 14378552 14378552) (.lf 15724784 15793231))) (.lf 21306334 21306334))) (.spC (.spT (.lf 26849282 26849282) (.lf 29535904 29696973)) (.spT (.lf 26844693 26844693) (.lf 29535904 29682544)))) (.spT (.spC (.spT (.spC (.spT (.lf 14368922 14368922) (.lf 15722086 15790748)) (.spT (.lf 14359336 14359336) (.lf 15714401 15783063))) (.lf 21295354 21295354)) (.spT (.spC (.spT (.lf 14349795 14349795) (.lf 15699063 15767738)) (.spT (.lf 14340299 14340299) (.lf 15691386 15760061))) (.lf 21284585 21284585))) (.spC (.spT (.lf 26840339 26840339) (.lf 29535904 29682530)) (.spT (.lf 26836219 26836219) (.lf 29535904 29682530)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩) (by decide +kernel) c4_B0a_sub_184_p0 c4_B0a_sub_184_p1) c4_B0a_sub_184_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩) (by decide +kernel) c4_B0a_sub_184_p3 c4_B0a_sub_184_p4) c4_B0a_sub_184_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩) (by decide +kernel) c4_B0a_sub_184_p6 c4_B0a_sub_184_p7) c4_B0a_sub_184_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩) (by decide +kernel) c4_B0a_sub_184_p9 c4_B0a_sub_184_p10) c4_B0a_sub_184_p11)))

private theorem c4_B0a_sub_185_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14330847 14330847) (.lf 15680551 15751062)) (.spT (.lf 14321439 14321439) (.lf 15680551 15743420))) (.lf 21274023 21274023)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14312075 14312075) (.lf 15665238 15735756)) (.spT (.lf 14302755 14302755) (.lf 15657604 15728122))) (.lf 21263668 21263668)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26832332 26832332) (.lf 29535918 29682530)) (.spT (.lf 26828675 26828675) (.lf 29535918 29682530))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14293479 14293479) (.lf 15657533 15726771)) (.spT (.lf 14284246 14284246) (.lf 15642287 15711525))) (.lf 21253518 21253518)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14275057 14275057) (.lf 15634664 15702514)) (.spT (.lf 14265910 14265910) (.lf 15627041 15694891))) (.lf 21243572 21243572)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26825247 26825247) (.lf 29535911 29678026)) (.spT (.lf 26822047 26822047) (.lf 29535911 29678026))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14256807 14256807) (.lf 15625486 15687493)) (.spT (.lf 14247746 14247746) (.lf 15610256 15672264))) (.lf 21233827 21233827)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14238727 14238727) (.lf 15602634 15664649)) (.spT (.lf 14229751 14229751) (.lf 15595023 15657038))) (.lf 21224284 21224284)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p8 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26819073 26819073) (.lf 29535890 29677999)) (.spT (.lf 26816323 26816323) (.lf 29535890 29677999))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p9 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14220818 14220818) (.lf 15587412 15654321)) (.spT (.lf 14211926 14211926) (.lf 15579805 15646714))) (.lf 21214939 21214939)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p10 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14203076 14203076) (.lf 15572182 15639102)) (.spT (.lf 14194268 14194268) (.lf 15564583 15623902))) (.lf 21205793 21205793)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_185_p11 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26813797 26813797) (.lf 29539502 29677960)) (.spT (.lf 26811493 26811493) (.lf 29539502 29677960))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_185 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14330847 14330847) (.lf 15680551 15751062)) (.spT (.lf 14321439 14321439) (.lf 15680551 15743420))) (.lf 21274023 21274023)) (.spT (.spC (.spT (.lf 14312075 14312075) (.lf 15665238 15735756)) (.spT (.lf 14302755 14302755) (.lf 15657604 15728122))) (.lf 21263668 21263668))) (.spC (.spT (.lf 26832332 26832332) (.lf 29535918 29682530)) (.spT (.lf 26828675 26828675) (.lf 29535918 29682530)))) (.spT (.spC (.spT (.spC (.spT (.lf 14293479 14293479) (.lf 15657533 15726771)) (.spT (.lf 14284246 14284246) (.lf 15642287 15711525))) (.lf 21253518 21253518)) (.spT (.spC (.spT (.lf 14275057 14275057) (.lf 15634664 15702514)) (.spT (.lf 14265910 14265910) (.lf 15627041 15694891))) (.lf 21243572 21243572))) (.spC (.spT (.lf 26825247 26825247) (.lf 29535911 29678026)) (.spT (.lf 26822047 26822047) (.lf 29535911 29678026))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14256807 14256807) (.lf 15625486 15687493)) (.spT (.lf 14247746 14247746) (.lf 15610256 15672264))) (.lf 21233827 21233827)) (.spT (.spC (.spT (.lf 14238727 14238727) (.lf 15602634 15664649)) (.spT (.lf 14229751 14229751) (.lf 15595023 15657038))) (.lf 21224284 21224284))) (.spC (.spT (.lf 26819073 26819073) (.lf 29535890 29677999)) (.spT (.lf 26816323 26816323) (.lf 29535890 29677999)))) (.spT (.spC (.spT (.spC (.spT (.lf 14220818 14220818) (.lf 15587412 15654321)) (.spT (.lf 14211926 14211926) (.lf 15579805 15646714))) (.lf 21214939 21214939)) (.spT (.spC (.spT (.lf 14203076 14203076) (.lf 15572182 15639102)) (.spT (.lf 14194268 14194268) (.lf 15564583 15623902))) (.lf 21205793 21205793))) (.spC (.spT (.lf 26813797 26813797) (.lf 29539502 29677960)) (.spT (.lf 26811493 26811493) (.lf 29539502 29677960)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩) (by decide +kernel) c4_B0a_sub_185_p0 c4_B0a_sub_185_p1) c4_B0a_sub_185_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩) (by decide +kernel) c4_B0a_sub_185_p3 c4_B0a_sub_185_p4) c4_B0a_sub_185_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩) (by decide +kernel) c4_B0a_sub_185_p6 c4_B0a_sub_185_p7) c4_B0a_sub_185_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩) (by decide +kernel) c4_B0a_sub_185_p9 c4_B0a_sub_185_p10) c4_B0a_sub_185_p11)))

private theorem c4_B0a_sub_186_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14185502 14185502) (.lf 15552415 15619328)) (.spT (.lf 14176777 14176777) (.lf 15544821 15611734))) (.lf 21196842 21196842)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14168093 14168093) (.lf 15537227 15601417)) (.spT (.lf 14159450 14159450) (.lf 15537227 15593826))) (.lf 21188087 21188087)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26809409 26809409) (.lf 29543061 29681475)) (.spT (.lf 26807545 26807545) (.lf 29543061 29681475))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14150847 14150847) (.lf 15525019 15589210)) (.spT (.lf 14142286 14142286) (.lf 15517434 15581626))) (.lf 21179526 21179526)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14133765 14133765) (.lf 15511936 15574038)) (.spT (.lf 14125285 14125285) (.lf 15504373 15566475))) (.lf 21171157 21171157)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26805898 26805898) (.lf 29543061 29681459)) (.spT (.lf 26804467 26804467) (.lf 32437777 32437777))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14116845 14116845) (.lf 15496806 15558929)) (.spT (.lf 14108445 14108445) (.lf 15489247 15551370))) (.lf 21162980 21162980)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14100084 14100084) (.lf 15481680 15542423)) (.spT (.lf 14091764 14091764) (.lf 15474124 15534867))) (.lf 21154992 21154992)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p8 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26803252 26803252) (.lf 32443525 32443525)) (.spT (.lf 26802251 26802251) (.lf 32449510 32449510))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p9 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14083483 14083483) (.lf 15464825 15522794)) (.spT (.lf 14075242 14075242) (.lf 15457274 15515243))) (.lf 21147193 21147193)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p10 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14067039 14067039) (.lf 15449737 15509093)) (.spT (.lf 14058876 14058876) (.lf 15442193 15501549))) (.lf 21139582 21139582)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_186_p11 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26801462 26801462) (.lf 32455731 32455731)) (.spT (.lf 26800885 26800885) (.lf 32462188 32462188))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_186 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14185502 14185502) (.lf 15552415 15619328)) (.spT (.lf 14176777 14176777) (.lf 15544821 15611734))) (.lf 21196842 21196842)) (.spT (.spC (.spT (.lf 14168093 14168093) (.lf 15537227 15601417)) (.spT (.lf 14159450 14159450) (.lf 15537227 15593826))) (.lf 21188087 21188087))) (.spC (.spT (.lf 26809409 26809409) (.lf 29543061 29681475)) (.spT (.lf 26807545 26807545) (.lf 29543061 29681475)))) (.spT (.spC (.spT (.spC (.spT (.lf 14150847 14150847) (.lf 15525019 15589210)) (.spT (.lf 14142286 14142286) (.lf 15517434 15581626))) (.lf 21179526 21179526)) (.spT (.spC (.spT (.lf 14133765 14133765) (.lf 15511936 15574038)) (.spT (.lf 14125285 14125285) (.lf 15504373 15566475))) (.lf 21171157 21171157))) (.spC (.spT (.lf 26805898 26805898) (.lf 29543061 29681459)) (.spT (.lf 26804467 26804467) (.lf 32437777 32437777))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14116845 14116845) (.lf 15496806 15558929)) (.spT (.lf 14108445 14108445) (.lf 15489247 15551370))) (.lf 21162980 21162980)) (.spT (.spC (.spT (.lf 14100084 14100084) (.lf 15481680 15542423)) (.spT (.lf 14091764 14091764) (.lf 15474124 15534867))) (.lf 21154992 21154992))) (.spC (.spT (.lf 26803252 26803252) (.lf 32443525 32443525)) (.spT (.lf 26802251 26802251) (.lf 32449510 32449510)))) (.spT (.spC (.spT (.spC (.spT (.lf 14083483 14083483) (.lf 15464825 15522794)) (.spT (.lf 14075242 14075242) (.lf 15457274 15515243))) (.lf 21147193 21147193)) (.spT (.spC (.spT (.lf 14067039 14067039) (.lf 15449737 15509093)) (.spT (.lf 14058876 14058876) (.lf 15442193 15501549))) (.lf 21139582 21139582))) (.spC (.spT (.lf 26801462 26801462) (.lf 32455731 32455731)) (.spT (.lf 26800885 26800885) (.lf 32462188 32462188)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩) (by decide +kernel) c4_B0a_sub_186_p0 c4_B0a_sub_186_p1) c4_B0a_sub_186_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩) (by decide +kernel) c4_B0a_sub_186_p3 c4_B0a_sub_186_p4) c4_B0a_sub_186_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩) (by decide +kernel) c4_B0a_sub_186_p6 c4_B0a_sub_186_p7) c4_B0a_sub_186_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩) (by decide +kernel) c4_B0a_sub_186_p9 c4_B0a_sub_186_p10) c4_B0a_sub_186_p11)))

private theorem c4_B0a_sub_187_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14050752 14050752) (.lf 15437517 15500489)) (.spT (.lf 14042667 14042667) (.lf 15429982 15492955))) (.lf 21132156 21132156)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14034621 14034621) (.lf 15422485 15485464)) (.spT (.lf 14026613 14026613) (.lf 15414958 15477938))) (.lf 21124916 21124916)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26800518 26800518) (.lf 32468879 32468879)) (.spT (.lf 26800360 26800360) (.lf 32475803 32475803))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14018643 14018643) (.lf 15407431 15467666)) (.spT (.lf 14010712 14010712) (.lf 15399908 15460143))) (.lf 21117860 21117860)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14002819 14002819) (.lf 15392414 15454032)) (.spT (.lf 13994964 13994964) (.lf 15384898 15446516))) (.lf 21110986 21110986)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26800409 26800409) (.lf 32482959 32482959)) (.spT (.lf 26800665 26800665) (.lf 32490345 32490345))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13987146 13987146) (.lf 15382130 15442367)) (.spT (.lf 13979366 13979366) (.lf 15374623 15434859))) (.lf 21104293 21104293)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13971624 13971624) (.lf 15367123 15427365)) (.spT (.lf 13963919 13963919) (.lf 15359620 15419861))) (.lf 21097781 21097781)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p8 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26801127 26801127) (.lf 32497960 32497960)) (.spT (.lf 26801793 26801793) (.lf 32505804 32505804))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p9 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13956252 13956252) (.lf 15352124 15409589)) (.spT (.lf 13948621 13948621) (.lf 15344624 15402090))) (.lf 21091449 21091449)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p10 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13941028 13941028) (.lf 15344624 15400721)) (.spT (.lf 13933471 13933471) (.lf 15337132 15393228))) (.lf 21085294 21085294)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_187_p11 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26802662 26802662) (.lf 32513875 32513875)) (.spT (.lf 26803733 26803733) (.lf 32522173 32522173))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_187 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14050752 14050752) (.lf 15437517 15500489)) (.spT (.lf 14042667 14042667) (.lf 15429982 15492955))) (.lf 21132156 21132156)) (.spT (.spC (.spT (.lf 14034621 14034621) (.lf 15422485 15485464)) (.spT (.lf 14026613 14026613) (.lf 15414958 15477938))) (.lf 21124916 21124916))) (.spC (.spT (.lf 26800518 26800518) (.lf 32468879 32468879)) (.spT (.lf 26800360 26800360) (.lf 32475803 32475803)))) (.spT (.spC (.spT (.spC (.spT (.lf 14018643 14018643) (.lf 15407431 15467666)) (.spT (.lf 14010712 14010712) (.lf 15399908 15460143))) (.lf 21117860 21117860)) (.spT (.spC (.spT (.lf 14002819 14002819) (.lf 15392414 15454032)) (.spT (.lf 13994964 13994964) (.lf 15384898 15446516))) (.lf 21110986 21110986))) (.spC (.spT (.lf 26800409 26800409) (.lf 32482959 32482959)) (.spT (.lf 26800665 26800665) (.lf 32490345 32490345))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13987146 13987146) (.lf 15382130 15442367)) (.spT (.lf 13979366 13979366) (.lf 15374623 15434859))) (.lf 21104293 21104293)) (.spT (.spC (.spT (.lf 13971624 13971624) (.lf 15367123 15427365)) (.spT (.lf 13963919 13963919) (.lf 15359620 15419861))) (.lf 21097781 21097781))) (.spC (.spT (.lf 26801127 26801127) (.lf 32497960 32497960)) (.spT (.lf 26801793 26801793) (.lf 32505804 32505804)))) (.spT (.spC (.spT (.spC (.spT (.lf 13956252 13956252) (.lf 15352124 15409589)) (.spT (.lf 13948621 13948621) (.lf 15344624 15402090))) (.lf 21091449 21091449)) (.spT (.spC (.spT (.lf 13941028 13941028) (.lf 15344624 15400721)) (.spT (.lf 13933471 13933471) (.lf 15337132 15393228))) (.lf 21085294 21085294))) (.spC (.spT (.lf 26802662 26802662) (.lf 32513875 32513875)) (.spT (.lf 26803733 26803733) (.lf 32522173 32522173)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩) (by decide +kernel) c4_B0a_sub_187_p0 c4_B0a_sub_187_p1) c4_B0a_sub_187_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩) (by decide +kernel) c4_B0a_sub_187_p3 c4_B0a_sub_187_p4) c4_B0a_sub_187_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩) (by decide +kernel) c4_B0a_sub_187_p6 c4_B0a_sub_187_p7) c4_B0a_sub_187_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩) (by decide +kernel) c4_B0a_sub_187_p9 c4_B0a_sub_187_p10) c4_B0a_sub_187_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14487511 14487511) (.lf 15825029 15895640)) (.spT (.lf 14477373 14477373) (.lf 15817309 15887921))) (.lf 21364429 21364429)) (.spT (.spC (.spT (.lf 14467282 14467282) (.lf 15809545 15885240)) (.spT (.lf 14457238 14457238) (.lf 15801833 15869816))) (.lf 21352378 21352378))) (.spC (.spT (.lf 26870024 26870024) (.lf 29557316 29703906)) (.spT (.lf 26864477 26864477) (.lf 29528508 29703906)))) (.spT (.spC (.spT (.spC (.spT (.lf 14447241 14447241) (.lf 15794121 15860172)) (.spT (.lf 14437290 14437290) (.lf 15778704 15852464))) (.lf 21340545 21340545)) (.spT (.spC (.spT (.lf 14427386 14427386) (.lf 15770951 15844718)) (.spT (.lf 14417528 14417528) (.lf 15770951 15837017))) (.lf 21328927 21328927))) (.spC (.spT (.lf 26859172 26859172) (.lf 29542891 29689467)) (.spT (.lf 26854108 26854108) (.lf 29542891 29689467))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14407716 14407716) (.lf 15755557 15821674)) (.spT (.lf 14397949 14397949) (.lf 15740171 15813981))) (.lf 21317524 21317524)) (.spT (.spC (.spT (.lf 14388228 14388228) (.lf 15740171 15808617)) (.spT (.lf 14378552 14378552) (.lf 15724784 15793231))) (.lf 21306334 21306334))) (.spC (.spT (.lf 26849282 26849282) (.lf 29535904 29696973)) (.spT (.lf 26844693 26844693) (.lf 29535904 29682544)))) (.spT (.spC (.spT (.spC (.spT (.lf 14368922 14368922) (.lf 15722086 15790748)) (.spT (.lf 14359336 14359336) (.lf 15714401 15783063))) (.lf 21295354 21295354)) (.spT (.spC (.spT (.lf 14349795 14349795) (.lf 15699063 15767738)) (.spT (.lf 14340299 14340299) (.lf 15691386 15760061))) (.lf 21284585 21284585))) (.spC (.spT (.lf 26840339 26840339) (.lf 29535904 29682530)) (.spT (.lf 26836219 26836219) (.lf 29535904 29682530)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14330847 14330847) (.lf 15680551 15751062)) (.spT (.lf 14321439 14321439) (.lf 15680551 15743420))) (.lf 21274023 21274023)) (.spT (.spC (.spT (.lf 14312075 14312075) (.lf 15665238 15735756)) (.spT (.lf 14302755 14302755) (.lf 15657604 15728122))) (.lf 21263668 21263668))) (.spC (.spT (.lf 26832332 26832332) (.lf 29535918 29682530)) (.spT (.lf 26828675 26828675) (.lf 29535918 29682530)))) (.spT (.spC (.spT (.spC (.spT (.lf 14293479 14293479) (.lf 15657533 15726771)) (.spT (.lf 14284246 14284246) (.lf 15642287 15711525))) (.lf 21253518 21253518)) (.spT (.spC (.spT (.lf 14275057 14275057) (.lf 15634664 15702514)) (.spT (.lf 14265910 14265910) (.lf 15627041 15694891))) (.lf 21243572 21243572))) (.spC (.spT (.lf 26825247 26825247) (.lf 29535911 29678026)) (.spT (.lf 26822047 26822047) (.lf 29535911 29678026))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14256807 14256807) (.lf 15625486 15687493)) (.spT (.lf 14247746 14247746) (.lf 15610256 15672264))) (.lf 21233827 21233827)) (.spT (.spC (.spT (.lf 14238727 14238727) (.lf 15602634 15664649)) (.spT (.lf 14229751 14229751) (.lf 15595023 15657038))) (.lf 21224284 21224284))) (.spC (.spT (.lf 26819073 26819073) (.lf 29535890 29677999)) (.spT (.lf 26816323 26816323) (.lf 29535890 29677999)))) (.spT (.spC (.spT (.spC (.spT (.lf 14220818 14220818) (.lf 15587412 15654321)) (.spT (.lf 14211926 14211926) (.lf 15579805 15646714))) (.lf 21214939 21214939)) (.spT (.spC (.spT (.lf 14203076 14203076) (.lf 15572182 15639102)) (.spT (.lf 14194268 14194268) (.lf 15564583 15623902))) (.lf 21205793 21205793))) (.spC (.spT (.lf 26813797 26813797) (.lf 29539502 29677960)) (.spT (.lf 26811493 26811493) (.lf 29539502 29677960)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14185502 14185502) (.lf 15552415 15619328)) (.spT (.lf 14176777 14176777) (.lf 15544821 15611734))) (.lf 21196842 21196842)) (.spT (.spC (.spT (.lf 14168093 14168093) (.lf 15537227 15601417)) (.spT (.lf 14159450 14159450) (.lf 15537227 15593826))) (.lf 21188087 21188087))) (.spC (.spT (.lf 26809409 26809409) (.lf 29543061 29681475)) (.spT (.lf 26807545 26807545) (.lf 29543061 29681475)))) (.spT (.spC (.spT (.spC (.spT (.lf 14150847 14150847) (.lf 15525019 15589210)) (.spT (.lf 14142286 14142286) (.lf 15517434 15581626))) (.lf 21179526 21179526)) (.spT (.spC (.spT (.lf 14133765 14133765) (.lf 15511936 15574038)) (.spT (.lf 14125285 14125285) (.lf 15504373 15566475))) (.lf 21171157 21171157))) (.spC (.spT (.lf 26805898 26805898) (.lf 29543061 29681459)) (.spT (.lf 26804467 26804467) (.lf 32437777 32437777))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14116845 14116845) (.lf 15496806 15558929)) (.spT (.lf 14108445 14108445) (.lf 15489247 15551370))) (.lf 21162980 21162980)) (.spT (.spC (.spT (.lf 14100084 14100084) (.lf 15481680 15542423)) (.spT (.lf 14091764 14091764) (.lf 15474124 15534867))) (.lf 21154992 21154992))) (.spC (.spT (.lf 26803252 26803252) (.lf 32443525 32443525)) (.spT (.lf 26802251 26802251) (.lf 32449510 32449510)))) (.spT (.spC (.spT (.spC (.spT (.lf 14083483 14083483) (.lf 15464825 15522794)) (.spT (.lf 14075242 14075242) (.lf 15457274 15515243))) (.lf 21147193 21147193)) (.spT (.spC (.spT (.lf 14067039 14067039) (.lf 15449737 15509093)) (.spT (.lf 14058876 14058876) (.lf 15442193 15501549))) (.lf 21139582 21139582))) (.spC (.spT (.lf 26801462 26801462) (.lf 32455731 32455731)) (.spT (.lf 26800885 26800885) (.lf 32462188 32462188)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14050752 14050752) (.lf 15437517 15500489)) (.spT (.lf 14042667 14042667) (.lf 15429982 15492955))) (.lf 21132156 21132156)) (.spT (.spC (.spT (.lf 14034621 14034621) (.lf 15422485 15485464)) (.spT (.lf 14026613 14026613) (.lf 15414958 15477938))) (.lf 21124916 21124916))) (.spC (.spT (.lf 26800518 26800518) (.lf 32468879 32468879)) (.spT (.lf 26800360 26800360) (.lf 32475803 32475803)))) (.spT (.spC (.spT (.spC (.spT (.lf 14018643 14018643) (.lf 15407431 15467666)) (.spT (.lf 14010712 14010712) (.lf 15399908 15460143))) (.lf 21117860 21117860)) (.spT (.spC (.spT (.lf 14002819 14002819) (.lf 15392414 15454032)) (.spT (.lf 13994964 13994964) (.lf 15384898 15446516))) (.lf 21110986 21110986))) (.spC (.spT (.lf 26800409 26800409) (.lf 32482959 32482959)) (.spT (.lf 26800665 26800665) (.lf 32490345 32490345))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13987146 13987146) (.lf 15382130 15442367)) (.spT (.lf 13979366 13979366) (.lf 15374623 15434859))) (.lf 21104293 21104293)) (.spT (.spC (.spT (.lf 13971624 13971624) (.lf 15367123 15427365)) (.spT (.lf 13963919 13963919) (.lf 15359620 15419861))) (.lf 21097781 21097781))) (.spC (.spT (.lf 26801127 26801127) (.lf 32497960 32497960)) (.spT (.lf 26801793 26801793) (.lf 32505804 32505804)))) (.spT (.spC (.spT (.spC (.spT (.lf 13956252 13956252) (.lf 15352124 15409589)) (.spT (.lf 13948621 13948621) (.lf 15344624 15402090))) (.lf 21091449 21091449)) (.spT (.spC (.spT (.lf 13941028 13941028) (.lf 15344624 15400721)) (.spT (.lf 13933471 13933471) (.lf 15337132 15393228))) (.lf 21085294 21085294))) (.spC (.spT (.lf 26802662 26802662) (.lf 32513875 32513875)) (.spT (.lf 26803733 26803733) (.lf 32522173 32522173)))))) = true) :=
  ⟨c4_B0a_sub_184, c4_B0a_sub_185, c4_B0a_sub_186, c4_B0a_sub_187⟩

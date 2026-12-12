-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:37:48.058208+00:00
-- url     : https://prove2.me/submissions/df89e0ab-d7c7-42b3-b059-847f1d3444e7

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

private theorem c4_B0d_sub_83_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14233328 14233328) (.lf 15276676 15896848)) (.spT (.lf 14197708 14197708) (.lf 15239453 15859624))) (.lf 20990794 20990794)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14162325 14162325) (.lf 15202010 15817839)) (.spT (.lf 14127176 14127176) (.lf 15157560 15780798))) (.lf 20908776 20908776)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26411039 26411039) (.lf 28505208 29705006)) (.spT (.lf 26320020 26320020) (.lf 28421941 29607861))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14092260 14092260) (.lf 15118100 15728896)) (.spT (.lf 14057573 14057573) (.lf 15088573 15699368))) (.lf 20827898 20827898)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14023114 14023114) (.lf 15061359 15674841)) (.spT (.lf 13988880 13988880) (.lf 15024678 15638159))) (.lf 20748138 20748138)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26230307 26230307) (.lf 28324795 29516234)) (.spT (.lf 26141874 26141874) (.lf 28228359 29406020))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13954869 13954869) (.lf 14987854 15600030)) (.spT (.lf 13921080 13921080) (.lf 14958638 15570814))) (.lf 20669474 20669474)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13887509 13887509) (.lf 14914871 15527478)) (.spT (.lf 13854154 13854154) (.lf 14885769 15498376))) (.lf 20591885 20591885)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26054696 26054696) (.lf 28152507 29334865)) (.spT (.lf 25968749 25968749) (.lf 28042751 29238828))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13821015 13821015) (.lf 14844289 15449331)) (.spT (.lf 13788087 13788087) (.lf 14815381 15420423))) (.lf 20515349 20515349)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13755371 13755371) (.lf 14786360 15391838)) (.spT (.lf 13722862 13722862) (.lf 14743167 15348645))) (.lf 20439846 20439846)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_83_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25884008 25884008) (.lf 27974353 29157572)) (.spT (.lf 25800450 25800450) (.lf 27879017 29062235))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_83 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14233328 14233328) (.lf 15276676 15896848)) (.spT (.lf 14197708 14197708) (.lf 15239453 15859624))) (.lf 20990794 20990794)) (.spT (.spC (.spT (.lf 14162325 14162325) (.lf 15202010 15817839)) (.spT (.lf 14127176 14127176) (.lf 15157560 15780798))) (.lf 20908776 20908776))) (.spC (.spT (.lf 26411039 26411039) (.lf 28505208 29705006)) (.spT (.lf 26320020 26320020) (.lf 28421941 29607861)))) (.spT (.spC (.spT (.spC (.spT (.lf 14092260 14092260) (.lf 15118100 15728896)) (.spT (.lf 14057573 14057573) (.lf 15088573 15699368))) (.lf 20827898 20827898)) (.spT (.spC (.spT (.lf 14023114 14023114) (.lf 15061359 15674841)) (.spT (.lf 13988880 13988880) (.lf 15024678 15638159))) (.lf 20748138 20748138))) (.spC (.spT (.lf 26230307 26230307) (.lf 28324795 29516234)) (.spT (.lf 26141874 26141874) (.lf 28228359 29406020))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13954869 13954869) (.lf 14987854 15600030)) (.spT (.lf 13921080 13921080) (.lf 14958638 15570814))) (.lf 20669474 20669474)) (.spT (.spC (.spT (.lf 13887509 13887509) (.lf 14914871 15527478)) (.spT (.lf 13854154 13854154) (.lf 14885769 15498376))) (.lf 20591885 20591885))) (.spC (.spT (.lf 26054696 26054696) (.lf 28152507 29334865)) (.spT (.lf 25968749 25968749) (.lf 28042751 29238828)))) (.spT (.spC (.spT (.spC (.spT (.lf 13821015 13821015) (.lf 14844289 15449331)) (.spT (.lf 13788087 13788087) (.lf 14815381 15420423))) (.lf 20515349 20515349)) (.spT (.spC (.spT (.lf 13755371 13755371) (.lf 14786360 15391838)) (.spT (.lf 13722862 13722862) (.lf 14743167 15348645))) (.lf 20439846 20439846))) (.spC (.spT (.lf 25884008 25884008) (.lf 27974353 29157572)) (.spT (.lf 25800450 25800450) (.lf 27879017 29062235)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩) (by decide +kernel) c4_B0d_sub_83_p0 c4_B0d_sub_83_p1) c4_B0d_sub_83_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩) (by decide +kernel) c4_B0d_sub_83_p3 c4_B0d_sub_83_p4) c4_B0d_sub_83_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩) (by decide +kernel) c4_B0d_sub_83_p6 c4_B0d_sub_83_p7) c4_B0d_sub_83_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩) (by decide +kernel) c4_B0d_sub_83_p9 c4_B0d_sub_83_p10) c4_B0d_sub_83_p11)))

private theorem c4_B0d_sub_84_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13690561 13690561) (.lf 14720335 15326106)) (.spT (.lf 13658463 13658463) (.lf 14691669 15297440))) (.lf 20365357 20365357)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13626568 13626568) (.lf 14655811 15258833)) (.spT (.lf 13594874 13594874) (.lf 14620100 15223122))) (.lf 20291862 20291862)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25718053 25718053) (.lf 27797787 28979512)) (.spT (.lf 25636795 25636795) (.lf 27703053 28884777))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13563379 13563379) (.lf 14589960 15200301)) (.spT (.lf 13532081 13532081) (.lf 14554409 15157640))) (.lf 20219344 20219344)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13500977 13500977) (.lf 14518970 15115558)) (.spT (.lf 13470067 13470067) (.lf 14490640 15094311))) (.lf 20147782 20147782)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25556654 25556654) (.lf 27621852 28801962)) (.spT (.lf 25477609 25477609) (.lf 27541204 28721315))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13439348 13439348) (.lf 14455311 15053849)) (.spT (.lf 13408819 13408819) (.lf 14427092 15025630))) (.lf 20077160 20077160)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13378478 13378478) (.lf 14398955 14996678)) (.spT (.lf 13348323 13348323) (.lf 14363819 14961541))) (.lf 20007460 20007460)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25399640 25399640) (.lf 27467238 28645586)) (.spT (.lf 25322726 25322726) (.lf 27373493 28551841))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13318353 13318353) (.lf 14335887 14933090)) (.spT (.lf 13288565 13288565) (.lf 14300887 14898091))) (.lf 19938666 19938666)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13258959 13258959) (.lf 14279942 14877579)) (.spT (.lf 13229532 13229532) (.lf 14252052 14849689))) (.lf 19870760 19870760)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_84_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25246849 25246849) (.lf 27293505 28459456)) (.spT (.lf 25171989 25171989) (.lf 27213699 28379650))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_84 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13690561 13690561) (.lf 14720335 15326106)) (.spT (.lf 13658463 13658463) (.lf 14691669 15297440))) (.lf 20365357 20365357)) (.spT (.spC (.spT (.lf 13626568 13626568) (.lf 14655811 15258833)) (.spT (.lf 13594874 13594874) (.lf 14620100 15223122))) (.lf 20291862 20291862))) (.spC (.spT (.lf 25718053 25718053) (.lf 27797787 28979512)) (.spT (.lf 25636795 25636795) (.lf 27703053 28884777)))) (.spT (.spC (.spT (.spC (.spT (.lf 13563379 13563379) (.lf 14589960 15200301)) (.spT (.lf 13532081 13532081) (.lf 14554409 15157640))) (.lf 20219344 20219344)) (.spT (.spC (.spT (.lf 13500977 13500977) (.lf 14518970 15115558)) (.spT (.lf 13470067 13470067) (.lf 14490640 15094311))) (.lf 20147782 20147782))) (.spC (.spT (.lf 25556654 25556654) (.lf 27621852 28801962)) (.spT (.lf 25477609 25477609) (.lf 27541204 28721315))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13439348 13439348) (.lf 14455311 15053849)) (.spT (.lf 13408819 13408819) (.lf 14427092 15025630))) (.lf 20077160 20077160)) (.spT (.spC (.spT (.lf 13378478 13378478) (.lf 14398955 14996678)) (.spT (.lf 13348323 13348323) (.lf 14363819 14961541))) (.lf 20007460 20007460))) (.spC (.spT (.lf 25399640 25399640) (.lf 27467238 28645586)) (.spT (.lf 25322726 25322726) (.lf 27373493 28551841)))) (.spT (.spC (.spT (.spC (.spT (.lf 13318353 13318353) (.lf 14335887 14933090)) (.spT (.lf 13288565 13288565) (.lf 14300887 14898091))) (.lf 19938666 19938666)) (.spT (.spC (.spT (.lf 13258959 13258959) (.lf 14279942 14877579)) (.spT (.lf 13229532 13229532) (.lf 14252052 14849689))) (.lf 19870760 19870760))) (.spC (.spT (.lf 25246849 25246849) (.lf 27293505 28459456)) (.spT (.lf 25171989 25171989) (.lf 27213699 28379650)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩) (by decide +kernel) c4_B0d_sub_84_p0 c4_B0d_sub_84_p1) c4_B0d_sub_84_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩) (by decide +kernel) c4_B0d_sub_84_p3 c4_B0d_sub_84_p4) c4_B0d_sub_84_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩) (by decide +kernel) c4_B0d_sub_84_p6 c4_B0d_sub_84_p7) c4_B0d_sub_84_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩) (by decide +kernel) c4_B0d_sub_84_p9 c4_B0d_sub_84_p10) c4_B0d_sub_84_p11)))

private theorem c4_B0d_sub_85_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13200283 13200283) (.lf 14218388 14817318)) (.spT (.lf 13171210 13171210) (.lf 14183624 14775602))) (.lf 19803727 19803727)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13142312 13142312) (.lf 14166588 14764012)) (.spT (.lf 13113587 13113587) (.lf 14132103 14729527))) (.lf 19737550 19737550)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25098128 25098128) (.lf 27149180 28313246)) (.spT (.lf 25025248 25025248) (.lf 27056656 28220722))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13085033 13085033) (.lf 14095854 14687009)) (.spT (.lf 13056650 13056650) (.lf 14068323 14659478))) (.lf 19672215 19672215)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13028435 13028435) (.lf 14042599 14637187)) (.spT (.lf 13000387 13000387) (.lf 14015212 14609800))) (.lf 19607707 19607707)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24953331 24953331) (.lf 26983667 28146191)) (.spT (.lf 24882360 24882360) (.lf 26904613 28067137))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12972505 12972505) (.lf 13984628 14574014)) (.spT (.lf 12944786 12944786) (.lf 13957354 14546740))) (.lf 19544011 19544011)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12917231 12917231) (.lf 13923368 14511966)) (.spT (.lf 12889836 12889836) (.lf 13896201 14484798))) (.lf 19481112 19481112)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24812319 24812319) (.lf 26839079 28000264)) (.spT (.lf 24743190 24743190) (.lf 26773585 27934771))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12862602 12862602) (.lf 13869086 14456476)) (.spT (.lf 12835526 12835526) (.lf 13842025 14429414))) (.lf 19418997 19418997)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12808607 12808607) (.lf 13821748 14412472)) (.spT (.lf 12781843 12781843) (.lf 13794766 14385490))) (.lf 19357652 19357652)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_85_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24674959 24674959) (.lf 26695300 27855155)) (.spT (.lf 24607609 24607609) (.lf 26630189 27790045))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_85 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13200283 13200283) (.lf 14218388 14817318)) (.spT (.lf 13171210 13171210) (.lf 14183624 14775602))) (.lf 19803727 19803727)) (.spT (.spC (.spT (.lf 13142312 13142312) (.lf 14166588 14764012)) (.spT (.lf 13113587 13113587) (.lf 14132103 14729527))) (.lf 19737550 19737550))) (.spC (.spT (.lf 25098128 25098128) (.lf 27149180 28313246)) (.spT (.lf 25025248 25025248) (.lf 27056656 28220722)))) (.spT (.spC (.spT (.spC (.spT (.lf 13085033 13085033) (.lf 14095854 14687009)) (.spT (.lf 13056650 13056650) (.lf 14068323 14659478))) (.lf 19672215 19672215)) (.spT (.spC (.spT (.lf 13028435 13028435) (.lf 14042599 14637187)) (.spT (.lf 13000387 13000387) (.lf 14015212 14609800))) (.lf 19607707 19607707))) (.spC (.spT (.lf 24953331 24953331) (.lf 26983667 28146191)) (.spT (.lf 24882360 24882360) (.lf 26904613 28067137))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12972505 12972505) (.lf 13984628 14574014)) (.spT (.lf 12944786 12944786) (.lf 13957354 14546740))) (.lf 19544011 19544011)) (.spT (.spC (.spT (.lf 12917231 12917231) (.lf 13923368 14511966)) (.spT (.lf 12889836 12889836) (.lf 13896201 14484798))) (.lf 19481112 19481112))) (.spC (.spT (.lf 24812319 24812319) (.lf 26839079 28000264)) (.spT (.lf 24743190 24743190) (.lf 26773585 27934771)))) (.spT (.spC (.spT (.spC (.spT (.lf 12862602 12862602) (.lf 13869086 14456476)) (.spT (.lf 12835526 12835526) (.lf 13842025 14429414))) (.lf 19418997 19418997)) (.spT (.spC (.spT (.lf 12808607 12808607) (.lf 13821748 14412472)) (.spT (.lf 12781843 12781843) (.lf 13794766 14385490))) (.lf 19357652 19357652))) (.spC (.spT (.lf 24674959 24674959) (.lf 26695300 27855155)) (.spT (.lf 24607609 24607609) (.lf 26630189 27790045)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213894801925010013972120731648, 0, true⟩) (by decide +kernel) c4_B0d_sub_85_p0 c4_B0d_sub_85_p1) c4_B0d_sub_85_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213972173177465350239301926912, 0, true⟩) (by decide +kernel) c4_B0d_sub_85_p3 c4_B0d_sub_85_p4) c4_B0d_sub_85_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214049544429920686506483122176, 0, true⟩) (by decide +kernel) c4_B0d_sub_85_p6 c4_B0d_sub_85_p7) c4_B0d_sub_85_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214126915682376022773664317440, 0, true⟩) (by decide +kernel) c4_B0d_sub_85_p9 c4_B0d_sub_85_p10) c4_B0d_sub_85_p11)))

private theorem c4_B0d_sub_86_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12755234 12755234) (.lf 13767836 14357758)) (.spT (.lf 12728778 12728778) (.lf 13740945 14330867))) (.lf 19297064 19297064)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12702474 12702474) (.lf 13707401 14291013)) (.spT (.lf 12676320 12676320) (.lf 13680603 14270915))) (.lf 19237219 19237219)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24541125 24541125) (.lf 26565130 27726116)) (.spT (.lf 24475492 24475492) (.lf 26487454 27648440))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12650316 12650316) (.lf 13662355 14250187)) (.spT (.lf 12624459 12624459) (.lf 13635723 14223555))) (.lf 19178106 19178106)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12598749 12598749) (.lf 13600664 14183850)) (.spT (.lf 12573184 12573184) (.lf 13574049 14150580))) (.lf 19119712 19119712)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24410696 24410696) (.lf 26435670 27608136)) (.spT (.lf 24346722 24346722) (.lf 26358448 27518044))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12547764 12547764) (.lf 13557434 14142345)) (.spT (.lf 12522486 12522486) (.lf 13530929 14109214))) (.lf 19062024 19062024)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12497350 12497350) (.lf 13507860 14094242)) (.spT (.lf 12472355 12472355) (.lf 13474978 14054784))) (.lf 19005031 19005031)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24283557 24283557) (.lf 26287116 27445290)) (.spT (.lf 24221187 24221187) (.lf 26235774 27393948))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12447499 12447499) (.lf 13448621 14028913)) (.spT (.lf 12422782 12422782) (.lf 13422405 14002697))) (.lf 18948721 18948721)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12398202 12398202) (.lf 13402766 13983439)) (.spT (.lf 12373757 12373757) (.lf 13376640 13957313))) (.lf 18893083 18893083)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_86_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24159598 24159598) (.lf 26159061 27315861)) (.spT (.lf 24098779 24098779) (.lf 26095259 27252058))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_86 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12755234 12755234) (.lf 13767836 14357758)) (.spT (.lf 12728778 12728778) (.lf 13740945 14330867))) (.lf 19297064 19297064)) (.spT (.spC (.spT (.lf 12702474 12702474) (.lf 13707401 14291013)) (.spT (.lf 12676320 12676320) (.lf 13680603 14270915))) (.lf 19237219 19237219))) (.spC (.spT (.lf 24541125 24541125) (.lf 26565130 27726116)) (.spT (.lf 24475492 24475492) (.lf 26487454 27648440)))) (.spT (.spC (.spT (.spC (.spT (.lf 12650316 12650316) (.lf 13662355 14250187)) (.spT (.lf 12624459 12624459) (.lf 13635723 14223555))) (.lf 19178106 19178106)) (.spT (.spC (.spT (.lf 12598749 12598749) (.lf 13600664 14183850)) (.spT (.lf 12573184 12573184) (.lf 13574049 14150580))) (.lf 19119712 19119712))) (.spC (.spT (.lf 24410696 24410696) (.lf 26435670 27608136)) (.spT (.lf 24346722 24346722) (.lf 26358448 27518044))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12547764 12547764) (.lf 13557434 14142345)) (.spT (.lf 12522486 12522486) (.lf 13530929 14109214))) (.lf 19062024 19062024)) (.spT (.spC (.spT (.lf 12497350 12497350) (.lf 13507860 14094242)) (.spT (.lf 12472355 12472355) (.lf 13474978 14054784))) (.lf 19005031 19005031))) (.spC (.spT (.lf 24283557 24283557) (.lf 26287116 27445290)) (.spT (.lf 24221187 24221187) (.lf 26235774 27393948)))) (.spT (.spC (.spT (.spC (.spT (.lf 12447499 12447499) (.lf 13448621 14028913)) (.spT (.lf 12422782 12422782) (.lf 13422405 14002697))) (.lf 18948721 18948721)) (.spT (.spC (.spT (.lf 12398202 12398202) (.lf 13402766 13983439)) (.spT (.lf 12373757 12373757) (.lf 13376640 13957313))) (.lf 18893083 18893083))) (.spC (.spT (.lf 24159598 24159598) (.lf 26159061 27315861)) (.spT (.lf 24098779 24098779) (.lf 26095259 27252058)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214204286934831359040845512704, 0, true⟩) (by decide +kernel) c4_B0d_sub_86_p0 c4_B0d_sub_86_p1) c4_B0d_sub_86_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214281658187286695308026707968, 0, true⟩) (by decide +kernel) c4_B0d_sub_86_p3 c4_B0d_sub_86_p4) c4_B0d_sub_86_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214359029439742031575207903232, 0, true⟩) (by decide +kernel) c4_B0d_sub_86_p6 c4_B0d_sub_86_p7) c4_B0d_sub_86_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214436400692197367842389098496, 0, true⟩) (by decide +kernel) c4_B0d_sub_86_p9 c4_B0d_sub_86_p10) c4_B0d_sub_86_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14233328 14233328) (.lf 15276676 15896848)) (.spT (.lf 14197708 14197708) (.lf 15239453 15859624))) (.lf 20990794 20990794)) (.spT (.spC (.spT (.lf 14162325 14162325) (.lf 15202010 15817839)) (.spT (.lf 14127176 14127176) (.lf 15157560 15780798))) (.lf 20908776 20908776))) (.spC (.spT (.lf 26411039 26411039) (.lf 28505208 29705006)) (.spT (.lf 26320020 26320020) (.lf 28421941 29607861)))) (.spT (.spC (.spT (.spC (.spT (.lf 14092260 14092260) (.lf 15118100 15728896)) (.spT (.lf 14057573 14057573) (.lf 15088573 15699368))) (.lf 20827898 20827898)) (.spT (.spC (.spT (.lf 14023114 14023114) (.lf 15061359 15674841)) (.spT (.lf 13988880 13988880) (.lf 15024678 15638159))) (.lf 20748138 20748138))) (.spC (.spT (.lf 26230307 26230307) (.lf 28324795 29516234)) (.spT (.lf 26141874 26141874) (.lf 28228359 29406020))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13954869 13954869) (.lf 14987854 15600030)) (.spT (.lf 13921080 13921080) (.lf 14958638 15570814))) (.lf 20669474 20669474)) (.spT (.spC (.spT (.lf 13887509 13887509) (.lf 14914871 15527478)) (.spT (.lf 13854154 13854154) (.lf 14885769 15498376))) (.lf 20591885 20591885))) (.spC (.spT (.lf 26054696 26054696) (.lf 28152507 29334865)) (.spT (.lf 25968749 25968749) (.lf 28042751 29238828)))) (.spT (.spC (.spT (.spC (.spT (.lf 13821015 13821015) (.lf 14844289 15449331)) (.spT (.lf 13788087 13788087) (.lf 14815381 15420423))) (.lf 20515349 20515349)) (.spT (.spC (.spT (.lf 13755371 13755371) (.lf 14786360 15391838)) (.spT (.lf 13722862 13722862) (.lf 14743167 15348645))) (.lf 20439846 20439846))) (.spC (.spT (.lf 25884008 25884008) (.lf 27974353 29157572)) (.spT (.lf 25800450 25800450) (.lf 27879017 29062235)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13690561 13690561) (.lf 14720335 15326106)) (.spT (.lf 13658463 13658463) (.lf 14691669 15297440))) (.lf 20365357 20365357)) (.spT (.spC (.spT (.lf 13626568 13626568) (.lf 14655811 15258833)) (.spT (.lf 13594874 13594874) (.lf 14620100 15223122))) (.lf 20291862 20291862))) (.spC (.spT (.lf 25718053 25718053) (.lf 27797787 28979512)) (.spT (.lf 25636795 25636795) (.lf 27703053 28884777)))) (.spT (.spC (.spT (.spC (.spT (.lf 13563379 13563379) (.lf 14589960 15200301)) (.spT (.lf 13532081 13532081) (.lf 14554409 15157640))) (.lf 20219344 20219344)) (.spT (.spC (.spT (.lf 13500977 13500977) (.lf 14518970 15115558)) (.spT (.lf 13470067 13470067) (.lf 14490640 15094311))) (.lf 20147782 20147782))) (.spC (.spT (.lf 25556654 25556654) (.lf 27621852 28801962)) (.spT (.lf 25477609 25477609) (.lf 27541204 28721315))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13439348 13439348) (.lf 14455311 15053849)) (.spT (.lf 13408819 13408819) (.lf 14427092 15025630))) (.lf 20077160 20077160)) (.spT (.spC (.spT (.lf 13378478 13378478) (.lf 14398955 14996678)) (.spT (.lf 13348323 13348323) (.lf 14363819 14961541))) (.lf 20007460 20007460))) (.spC (.spT (.lf 25399640 25399640) (.lf 27467238 28645586)) (.spT (.lf 25322726 25322726) (.lf 27373493 28551841)))) (.spT (.spC (.spT (.spC (.spT (.lf 13318353 13318353) (.lf 14335887 14933090)) (.spT (.lf 13288565 13288565) (.lf 14300887 14898091))) (.lf 19938666 19938666)) (.spT (.spC (.spT (.lf 13258959 13258959) (.lf 14279942 14877579)) (.spT (.lf 13229532 13229532) (.lf 14252052 14849689))) (.lf 19870760 19870760))) (.spC (.spT (.lf 25246849 25246849) (.lf 27293505 28459456)) (.spT (.lf 25171989 25171989) (.lf 27213699 28379650)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13200283 13200283) (.lf 14218388 14817318)) (.spT (.lf 13171210 13171210) (.lf 14183624 14775602))) (.lf 19803727 19803727)) (.spT (.spC (.spT (.lf 13142312 13142312) (.lf 14166588 14764012)) (.spT (.lf 13113587 13113587) (.lf 14132103 14729527))) (.lf 19737550 19737550))) (.spC (.spT (.lf 25098128 25098128) (.lf 27149180 28313246)) (.spT (.lf 25025248 25025248) (.lf 27056656 28220722)))) (.spT (.spC (.spT (.spC (.spT (.lf 13085033 13085033) (.lf 14095854 14687009)) (.spT (.lf 13056650 13056650) (.lf 14068323 14659478))) (.lf 19672215 19672215)) (.spT (.spC (.spT (.lf 13028435 13028435) (.lf 14042599 14637187)) (.spT (.lf 13000387 13000387) (.lf 14015212 14609800))) (.lf 19607707 19607707))) (.spC (.spT (.lf 24953331 24953331) (.lf 26983667 28146191)) (.spT (.lf 24882360 24882360) (.lf 26904613 28067137))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12972505 12972505) (.lf 13984628 14574014)) (.spT (.lf 12944786 12944786) (.lf 13957354 14546740))) (.lf 19544011 19544011)) (.spT (.spC (.spT (.lf 12917231 12917231) (.lf 13923368 14511966)) (.spT (.lf 12889836 12889836) (.lf 13896201 14484798))) (.lf 19481112 19481112))) (.spC (.spT (.lf 24812319 24812319) (.lf 26839079 28000264)) (.spT (.lf 24743190 24743190) (.lf 26773585 27934771)))) (.spT (.spC (.spT (.spC (.spT (.lf 12862602 12862602) (.lf 13869086 14456476)) (.spT (.lf 12835526 12835526) (.lf 13842025 14429414))) (.lf 19418997 19418997)) (.spT (.spC (.spT (.lf 12808607 12808607) (.lf 13821748 14412472)) (.spT (.lf 12781843 12781843) (.lf 13794766 14385490))) (.lf 19357652 19357652))) (.spC (.spT (.lf 24674959 24674959) (.lf 26695300 27855155)) (.spT (.lf 24607609 24607609) (.lf 26630189 27790045)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12755234 12755234) (.lf 13767836 14357758)) (.spT (.lf 12728778 12728778) (.lf 13740945 14330867))) (.lf 19297064 19297064)) (.spT (.spC (.spT (.lf 12702474 12702474) (.lf 13707401 14291013)) (.spT (.lf 12676320 12676320) (.lf 13680603 14270915))) (.lf 19237219 19237219))) (.spC (.spT (.lf 24541125 24541125) (.lf 26565130 27726116)) (.spT (.lf 24475492 24475492) (.lf 26487454 27648440)))) (.spT (.spC (.spT (.spC (.spT (.lf 12650316 12650316) (.lf 13662355 14250187)) (.spT (.lf 12624459 12624459) (.lf 13635723 14223555))) (.lf 19178106 19178106)) (.spT (.spC (.spT (.lf 12598749 12598749) (.lf 13600664 14183850)) (.spT (.lf 12573184 12573184) (.lf 13574049 14150580))) (.lf 19119712 19119712))) (.spC (.spT (.lf 24410696 24410696) (.lf 26435670 27608136)) (.spT (.lf 24346722 24346722) (.lf 26358448 27518044))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12547764 12547764) (.lf 13557434 14142345)) (.spT (.lf 12522486 12522486) (.lf 13530929 14109214))) (.lf 19062024 19062024)) (.spT (.spC (.spT (.lf 12497350 12497350) (.lf 13507860 14094242)) (.spT (.lf 12472355 12472355) (.lf 13474978 14054784))) (.lf 19005031 19005031))) (.spC (.spT (.lf 24283557 24283557) (.lf 26287116 27445290)) (.spT (.lf 24221187 24221187) (.lf 26235774 27393948)))) (.spT (.spC (.spT (.spC (.spT (.lf 12447499 12447499) (.lf 13448621 14028913)) (.spT (.lf 12422782 12422782) (.lf 13422405 14002697))) (.lf 18948721 18948721)) (.spT (.spC (.spT (.lf 12398202 12398202) (.lf 13402766 13983439)) (.spT (.lf 12373757 12373757) (.lf 13376640 13957313))) (.lf 18893083 18893083))) (.spC (.spT (.lf 24159598 24159598) (.lf 26159061 27315861)) (.spT (.lf 24098779 24098779) (.lf 26095259 27252058)))))) = true) :=
  ⟨c4_B0d_sub_83, c4_B0d_sub_84, c4_B0d_sub_85, c4_B0d_sub_86⟩

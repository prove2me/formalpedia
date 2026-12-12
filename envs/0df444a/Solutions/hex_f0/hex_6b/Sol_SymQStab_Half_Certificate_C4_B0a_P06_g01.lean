-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P06_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:45:05.692171+00:00
-- url     : https://prove2.me/submissions/00c50be1-9153-4a31-8bdf-e1204795629e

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

private theorem c4_B0a_sub_98_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14019167 14019167) (.lf 16689633 16689633)) (.spT (.lf 13984083 13984083) (.lf 16652312 16652312))) (.spC (.spT (.lf 19360098 19360098) (.lf 20640366 20757734)) (.spT (.lf 19320540 19320540) (.lf 20600112 20717480)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13949232 13949232) (.lf 16615245 16615245)) (.spT (.lf 13914612 13914612) (.lf 16578429 16578429))) (.spC (.spT (.lf 19281257 19281257) (.lf 20554353 20674340)) (.spT (.lf 19242245 19242245) (.lf 20514227 20634214)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26013646 26013646) (.lf 31352336 31352336)) (.spT (.lf 25923997 25923997) (.lf 31253821 31253821))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13880221 13880221) (.lf 16541862 16541862)) (.spT (.lf 13846056 13846056) (.lf 16505542 16505542))) (.spC (.spT (.lf 19203503 19203503) (.lf 20475967 20596644)) (.spT (.lf 19165027 19165027) (.lf 20436034 20556710)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13812116 13812116) (.lf 16469466 16469466)) (.spT (.lf 13778397 13778397) (.lf 16433631 16433631))) (.spC (.spT (.lf 19126816 19126816) (.lf 20396217 20516835)) (.spT (.lf 19088865 19088865) (.lf 20356438 20477057)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25835634 25835634) (.lf 31156755 31156755)) (.spT (.lf 25748532 25748532) (.lf 31061111 31061111))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13744898 13744898) (.lf 16398036 16398036)) (.spT (.lf 13711617 13711617) (.lf 16362677 16362677))) (.spC (.spT (.lf 19051173 19051173) (.lf 20316719 20438823)) (.spT (.lf 19013738 19013738) (.lf 20277116 20399219)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13678551 13678551) (.lf 16327554 16327554)) (.spT (.lf 13645699 13645699) (.lf 16292662 16292662))) (.spC (.spT (.lf 18976556 18976556) (.lf 20242292 20358295)) (.spT (.lf 18939626 18939626) (.lf 20202776 20318779)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25662666 25662666) (.lf 30966859 30966859)) (.spT (.lf 25578011 25578011) (.lf 30873973 30873973))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13613057 13613057) (.lf 16258001 16258001)) (.spT (.lf 13580626 13580626) (.lf 16223567 16223567))) (.spC (.spT (.lf 18902944 18902944) (.lf 20168079 20285597)) (.spT (.lf 18866509 18866509) (.lf 20138521 20256039)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13548401 13548401) (.lf 16189359 16189359)) (.spT (.lf 13516382 13516382) (.lf 16155375 16155375))) (.spC (.spT (.lf 18830317 18830317) (.lf 20089302 20205470)) (.spT (.lf 18794368 18794368) (.lf 20059874 20176042)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_98_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25494546 25494546) (.lf 30782426 30782426)) (.spT (.lf 25412245 25412245) (.lf 30692192 30692192))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_98 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14019167 14019167) (.lf 16689633 16689633)) (.spT (.lf 13984083 13984083) (.lf 16652312 16652312))) (.spC (.spT (.lf 19360098 19360098) (.lf 20640366 20757734)) (.spT (.lf 19320540 19320540) (.lf 20600112 20717480)))) (.spT (.spC (.spT (.lf 13949232 13949232) (.lf 16615245 16615245)) (.spT (.lf 13914612 13914612) (.lf 16578429 16578429))) (.spC (.spT (.lf 19281257 19281257) (.lf 20554353 20674340)) (.spT (.lf 19242245 19242245) (.lf 20514227 20634214))))) (.spC (.spT (.lf 26013646 26013646) (.lf 31352336 31352336)) (.spT (.lf 25923997 25923997) (.lf 31253821 31253821)))) (.spT (.spC (.spT (.spC (.spT (.lf 13880221 13880221) (.lf 16541862 16541862)) (.spT (.lf 13846056 13846056) (.lf 16505542 16505542))) (.spC (.spT (.lf 19203503 19203503) (.lf 20475967 20596644)) (.spT (.lf 19165027 19165027) (.lf 20436034 20556710)))) (.spT (.spC (.spT (.lf 13812116 13812116) (.lf 16469466 16469466)) (.spT (.lf 13778397 13778397) (.lf 16433631 16433631))) (.spC (.spT (.lf 19126816 19126816) (.lf 20396217 20516835)) (.spT (.lf 19088865 19088865) (.lf 20356438 20477057))))) (.spC (.spT (.lf 25835634 25835634) (.lf 31156755 31156755)) (.spT (.lf 25748532 25748532) (.lf 31061111 31061111))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13744898 13744898) (.lf 16398036 16398036)) (.spT (.lf 13711617 13711617) (.lf 16362677 16362677))) (.spC (.spT (.lf 19051173 19051173) (.lf 20316719 20438823)) (.spT (.lf 19013738 19013738) (.lf 20277116 20399219)))) (.spT (.spC (.spT (.lf 13678551 13678551) (.lf 16327554 16327554)) (.spT (.lf 13645699 13645699) (.lf 16292662 16292662))) (.spC (.spT (.lf 18976556 18976556) (.lf 20242292 20358295)) (.spT (.lf 18939626 18939626) (.lf 20202776 20318779))))) (.spC (.spT (.lf 25662666 25662666) (.lf 30966859 30966859)) (.spT (.lf 25578011 25578011) (.lf 30873973 30873973)))) (.spT (.spC (.spT (.spC (.spT (.lf 13613057 13613057) (.lf 16258001 16258001)) (.spT (.lf 13580626 13580626) (.lf 16223567 16223567))) (.spC (.spT (.lf 18902944 18902944) (.lf 20168079 20285597)) (.spT (.lf 18866509 18866509) (.lf 20138521 20256039)))) (.spT (.spC (.spT (.lf 13548401 13548401) (.lf 16189359 16189359)) (.spT (.lf 13516382 13516382) (.lf 16155375 16155375))) (.spC (.spT (.lf 18830317 18830317) (.lf 20089302 20205470)) (.spT (.lf 18794368 18794368) (.lf 20059874 20176042))))) (.spC (.spT (.lf 25494546 25494546) (.lf 30782426 30782426)) (.spT (.lf 25412245 25412245) (.lf 30692192 30692192)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213275831905367323834671169536, 0, true⟩) (by decide +kernel) c4_B0a_sub_98_p0 c4_B0a_sub_98_p1) c4_B0a_sub_98_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213353203157822660101852364800, 0, true⟩) (by decide +kernel) c4_B0a_sub_98_p3 c4_B0a_sub_98_p4) c4_B0a_sub_98_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213430574410277996369033560064, 0, true⟩) (by decide +kernel) c4_B0a_sub_98_p6 c4_B0a_sub_98_p7) c4_B0a_sub_98_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213507945662733332636214755328, 0, true⟩) (by decide +kernel) c4_B0a_sub_98_p9 c4_B0a_sub_98_p10) c4_B0a_sub_98_p11)))

private theorem c4_B0a_sub_99_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13484566 13484566) (.lf 16121612 16121612)) (.spT (.lf 13452952 13452952) (.lf 16088068 16088068))) (.spC (.spT (.lf 18758658 18758658) (.lf 20017091 20134979)) (.spT (.lf 18723184 18723184) (.lf 19977995 20095883)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13421537 13421537) (.lf 16054742 16054742)) (.spT (.lf 13390320 13390320) (.lf 16021630 16021630))) (.spC (.spT (.lf 18687946 18687946) (.lf 19948977 20066789)) (.spT (.lf 18652941 18652941) (.lf 19910033 20027845)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25331088 25331088) (.lf 30603246 30603246)) (.spT (.lf 25251053 25251053) (.lf 30515563 30515563))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13359298 13359298) (.lf 15988732 15988732)) (.spT (.lf 13328471 13328471) (.lf 15956045 15956045))) (.spC (.spT (.lf 18618165 18618165) (.lf 19871057 19990405)) (.spT (.lf 18583619 18583619) (.lf 19832246 19951594)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13297836 13297836) (.lf 15923567 15923567)) (.spT (.lf 13267391 13267391) (.lf 15891296 15891296))) (.spC (.spT (.lf 18549298 18549298) (.lf 19803402 19917526)) (.spT (.lf 18515201 18515201) (.lf 19774407 19888531)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25172117 25172117) (.lf 30429120 30429120)) (.spT (.lf 25094262 25094262) (.lf 30343894 30343894))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13237134 13237134) (.lf 15859230 15859230)) (.spT (.lf 13207064 13207064) (.lf 15827368 15827368))) (.spC (.spT (.lf 18481326 18481326) (.lf 19726212 19837390)) (.spT (.lf 18447671 18447671) (.lf 19697344 19808522)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13177180 13177180) (.lf 15795707 15795707)) (.spT (.lf 13147479 13147479) (.lf 15764246 15764246))) (.spC (.spT (.lf 18414234 18414234) (.lf 19668509 19779639)) (.spT (.lf 18381013 18381013) (.lf 19630150 19741280)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25017465 25017465) (.lf 30259861 30259861)) (.spT (.lf 24941709 24941709) (.lf 30176999 30176999))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13117959 13117959) (.lf 15732982 15732982)) (.spT (.lf 13088620 13088620) (.lf 15701915 15701915))) (.spC (.spT (.lf 18348005 18348005) (.lf 19601423 19712773)) (.spT (.lf 18315210 18315210) (.lf 19563214 19674564)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13059459 13059459) (.lf 15671041 15671041)) (.spT (.lf 13030475 13030475) (.lf 15640361 15640361))) (.spC (.spT (.lf 18282624 18282624) (.lf 19529429 19640692)) (.spT (.lf 18250246 18250246) (.lf 19500835 19612099)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_99_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24866974 24866974) (.lf 30095288 30095288)) (.spT (.lf 24793240 24793240) (.lf 30014705 30014705))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_99 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13484566 13484566) (.lf 16121612 16121612)) (.spT (.lf 13452952 13452952) (.lf 16088068 16088068))) (.spC (.spT (.lf 18758658 18758658) (.lf 20017091 20134979)) (.spT (.lf 18723184 18723184) (.lf 19977995 20095883)))) (.spT (.spC (.spT (.lf 13421537 13421537) (.lf 16054742 16054742)) (.spT (.lf 13390320 13390320) (.lf 16021630 16021630))) (.spC (.spT (.lf 18687946 18687946) (.lf 19948977 20066789)) (.spT (.lf 18652941 18652941) (.lf 19910033 20027845))))) (.spC (.spT (.lf 25331088 25331088) (.lf 30603246 30603246)) (.spT (.lf 25251053 25251053) (.lf 30515563 30515563)))) (.spT (.spC (.spT (.spC (.spT (.lf 13359298 13359298) (.lf 15988732 15988732)) (.spT (.lf 13328471 13328471) (.lf 15956045 15956045))) (.spC (.spT (.lf 18618165 18618165) (.lf 19871057 19990405)) (.spT (.lf 18583619 18583619) (.lf 19832246 19951594)))) (.spT (.spC (.spT (.lf 13297836 13297836) (.lf 15923567 15923567)) (.spT (.lf 13267391 13267391) (.lf 15891296 15891296))) (.spC (.spT (.lf 18549298 18549298) (.lf 19803402 19917526)) (.spT (.lf 18515201 18515201) (.lf 19774407 19888531))))) (.spC (.spT (.lf 25172117 25172117) (.lf 30429120 30429120)) (.spT (.lf 25094262 25094262) (.lf 30343894 30343894))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13237134 13237134) (.lf 15859230 15859230)) (.spT (.lf 13207064 13207064) (.lf 15827368 15827368))) (.spC (.spT (.lf 18481326 18481326) (.lf 19726212 19837390)) (.spT (.lf 18447671 18447671) (.lf 19697344 19808522)))) (.spT (.spC (.spT (.lf 13177180 13177180) (.lf 15795707 15795707)) (.spT (.lf 13147479 13147479) (.lf 15764246 15764246))) (.spC (.spT (.lf 18414234 18414234) (.lf 19668509 19779639)) (.spT (.lf 18381013 18381013) (.lf 19630150 19741280))))) (.spC (.spT (.lf 25017465 25017465) (.lf 30259861 30259861)) (.spT (.lf 24941709 24941709) (.lf 30176999 30176999)))) (.spT (.spC (.spT (.spC (.spT (.lf 13117959 13117959) (.lf 15732982 15732982)) (.spT (.lf 13088620 13088620) (.lf 15701915 15701915))) (.spC (.spT (.lf 18348005 18348005) (.lf 19601423 19712773)) (.spT (.lf 18315210 18315210) (.lf 19563214 19674564)))) (.spT (.spC (.spT (.lf 13059459 13059459) (.lf 15671041 15671041)) (.spT (.lf 13030475 13030475) (.lf 15640361 15640361))) (.spC (.spT (.lf 18282624 18282624) (.lf 19529429 19640692)) (.spT (.lf 18250246 18250246) (.lf 19500835 19612099))))) (.spC (.spT (.lf 24866974 24866974) (.lf 30095288 30095288)) (.spT (.lf 24793240 24793240) (.lf 30014705 30014705)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213585316915188668903395950592, 0, true⟩) (by decide +kernel) c4_B0a_sub_99_p0 c4_B0a_sub_99_p1) c4_B0a_sub_99_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213662688167644005170577145856, 0, true⟩) (by decide +kernel) c4_B0a_sub_99_p3 c4_B0a_sub_99_p4) c4_B0a_sub_99_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213740059420099341437758341120, 0, true⟩) (by decide +kernel) c4_B0a_sub_99_p6 c4_B0a_sub_99_p7) c4_B0a_sub_99_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213817430672554677704939536384, 0, true⟩) (by decide +kernel) c4_B0a_sub_99_p9 c4_B0a_sub_99_p10) c4_B0a_sub_99_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14019167 14019167) (.lf 16689633 16689633)) (.spT (.lf 13984083 13984083) (.lf 16652312 16652312))) (.spC (.spT (.lf 19360098 19360098) (.lf 20640366 20757734)) (.spT (.lf 19320540 19320540) (.lf 20600112 20717480)))) (.spT (.spC (.spT (.lf 13949232 13949232) (.lf 16615245 16615245)) (.spT (.lf 13914612 13914612) (.lf 16578429 16578429))) (.spC (.spT (.lf 19281257 19281257) (.lf 20554353 20674340)) (.spT (.lf 19242245 19242245) (.lf 20514227 20634214))))) (.spC (.spT (.lf 26013646 26013646) (.lf 31352336 31352336)) (.spT (.lf 25923997 25923997) (.lf 31253821 31253821)))) (.spT (.spC (.spT (.spC (.spT (.lf 13880221 13880221) (.lf 16541862 16541862)) (.spT (.lf 13846056 13846056) (.lf 16505542 16505542))) (.spC (.spT (.lf 19203503 19203503) (.lf 20475967 20596644)) (.spT (.lf 19165027 19165027) (.lf 20436034 20556710)))) (.spT (.spC (.spT (.lf 13812116 13812116) (.lf 16469466 16469466)) (.spT (.lf 13778397 13778397) (.lf 16433631 16433631))) (.spC (.spT (.lf 19126816 19126816) (.lf 20396217 20516835)) (.spT (.lf 19088865 19088865) (.lf 20356438 20477057))))) (.spC (.spT (.lf 25835634 25835634) (.lf 31156755 31156755)) (.spT (.lf 25748532 25748532) (.lf 31061111 31061111))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13744898 13744898) (.lf 16398036 16398036)) (.spT (.lf 13711617 13711617) (.lf 16362677 16362677))) (.spC (.spT (.lf 19051173 19051173) (.lf 20316719 20438823)) (.spT (.lf 19013738 19013738) (.lf 20277116 20399219)))) (.spT (.spC (.spT (.lf 13678551 13678551) (.lf 16327554 16327554)) (.spT (.lf 13645699 13645699) (.lf 16292662 16292662))) (.spC (.spT (.lf 18976556 18976556) (.lf 20242292 20358295)) (.spT (.lf 18939626 18939626) (.lf 20202776 20318779))))) (.spC (.spT (.lf 25662666 25662666) (.lf 30966859 30966859)) (.spT (.lf 25578011 25578011) (.lf 30873973 30873973)))) (.spT (.spC (.spT (.spC (.spT (.lf 13613057 13613057) (.lf 16258001 16258001)) (.spT (.lf 13580626 13580626) (.lf 16223567 16223567))) (.spC (.spT (.lf 18902944 18902944) (.lf 20168079 20285597)) (.spT (.lf 18866509 18866509) (.lf 20138521 20256039)))) (.spT (.spC (.spT (.lf 13548401 13548401) (.lf 16189359 16189359)) (.spT (.lf 13516382 13516382) (.lf 16155375 16155375))) (.spC (.spT (.lf 18830317 18830317) (.lf 20089302 20205470)) (.spT (.lf 18794368 18794368) (.lf 20059874 20176042))))) (.spC (.spT (.lf 25494546 25494546) (.lf 30782426 30782426)) (.spT (.lf 25412245 25412245) (.lf 30692192 30692192)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13484566 13484566) (.lf 16121612 16121612)) (.spT (.lf 13452952 13452952) (.lf 16088068 16088068))) (.spC (.spT (.lf 18758658 18758658) (.lf 20017091 20134979)) (.spT (.lf 18723184 18723184) (.lf 19977995 20095883)))) (.spT (.spC (.spT (.lf 13421537 13421537) (.lf 16054742 16054742)) (.spT (.lf 13390320 13390320) (.lf 16021630 16021630))) (.spC (.spT (.lf 18687946 18687946) (.lf 19948977 20066789)) (.spT (.lf 18652941 18652941) (.lf 19910033 20027845))))) (.spC (.spT (.lf 25331088 25331088) (.lf 30603246 30603246)) (.spT (.lf 25251053 25251053) (.lf 30515563 30515563)))) (.spT (.spC (.spT (.spC (.spT (.lf 13359298 13359298) (.lf 15988732 15988732)) (.spT (.lf 13328471 13328471) (.lf 15956045 15956045))) (.spC (.spT (.lf 18618165 18618165) (.lf 19871057 19990405)) (.spT (.lf 18583619 18583619) (.lf 19832246 19951594)))) (.spT (.spC (.spT (.lf 13297836 13297836) (.lf 15923567 15923567)) (.spT (.lf 13267391 13267391) (.lf 15891296 15891296))) (.spC (.spT (.lf 18549298 18549298) (.lf 19803402 19917526)) (.spT (.lf 18515201 18515201) (.lf 19774407 19888531))))) (.spC (.spT (.lf 25172117 25172117) (.lf 30429120 30429120)) (.spT (.lf 25094262 25094262) (.lf 30343894 30343894))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13237134 13237134) (.lf 15859230 15859230)) (.spT (.lf 13207064 13207064) (.lf 15827368 15827368))) (.spC (.spT (.lf 18481326 18481326) (.lf 19726212 19837390)) (.spT (.lf 18447671 18447671) (.lf 19697344 19808522)))) (.spT (.spC (.spT (.lf 13177180 13177180) (.lf 15795707 15795707)) (.spT (.lf 13147479 13147479) (.lf 15764246 15764246))) (.spC (.spT (.lf 18414234 18414234) (.lf 19668509 19779639)) (.spT (.lf 18381013 18381013) (.lf 19630150 19741280))))) (.spC (.spT (.lf 25017465 25017465) (.lf 30259861 30259861)) (.spT (.lf 24941709 24941709) (.lf 30176999 30176999)))) (.spT (.spC (.spT (.spC (.spT (.lf 13117959 13117959) (.lf 15732982 15732982)) (.spT (.lf 13088620 13088620) (.lf 15701915 15701915))) (.spC (.spT (.lf 18348005 18348005) (.lf 19601423 19712773)) (.spT (.lf 18315210 18315210) (.lf 19563214 19674564)))) (.spT (.spC (.spT (.lf 13059459 13059459) (.lf 15671041 15671041)) (.spT (.lf 13030475 13030475) (.lf 15640361 15640361))) (.spC (.spT (.lf 18282624 18282624) (.lf 19529429 19640692)) (.spT (.lf 18250246 18250246) (.lf 19500835 19612099))))) (.spC (.spT (.lf 24866974 24866974) (.lf 30095288 30095288)) (.spT (.lf 24793240 24793240) (.lf 30014705 30014705)))))) = true) :=
  ⟨c4_B0a_sub_98, c4_B0a_sub_99⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P10_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:13.312714+00:00
-- url     : https://prove2.me/submissions/4dadfe15-8bb8-4694-88e0-16bf32fcfbc8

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

private theorem c4_B0d_sub_190_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14907528 14907528) (.lf 16150378 16232442)) (.spT (.lf 14904646 14904646) (.lf 16150378 16232442))) (.lf 21423882 21423882)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14901788 14901788) (.lf 16142496 16224560)) (.spT (.lf 14898954 14898954) (.lf 16142496 16224560))) (.lf 21415665 21415665)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26638120 26638120) (.lf 29131157 29292477)) (.spT (.lf 26627904 26627904) (.lf 29116940 29278260))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14896143 14896143) (.lf 16142492 16224579)) (.spT (.lf 14893357 14893357) (.lf 16134614 16216701))) (.lf 21407587 21407587)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14890594 14890594) (.lf 16137137 16216715)) (.spT (.lf 14887855 14887855) (.lf 16129253 16208831))) (.lf 21399645 21399645)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26617859 26617859) (.lf 29102723 29264027)) (.spT (.lf 26607984 26607984) (.lf 29102723 29249816))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14885140 14885140) (.lf 16126743 16207590)) (.spT (.lf 14882449 14882449) (.lf 16126743 16207590))) (.lf 21391841 21391841)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14879781 14879781) (.lf 16118869 16199719)) (.spT (.lf 14877137 14877137) (.lf 16118869 16199719))) (.lf 21384173 21384173)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26598280 26598280) (.lf 29088526 29238142)) (.spT (.lf 26588746 26588746) (.lf 29074323 29223938))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14874517 14874517) (.lf 16118869 16191884)) (.spT (.lf 14871920 14871920) (.lf 16118869 16191884))) (.lf 21376641 21376641)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14869347 14869347) (.lf 16111002 16189351)) (.spT (.lf 14866798 14866798) (.lf 16111002 16189351))) (.lf 21369245 21369245)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_190_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26579381 26579381) (.lf 29074323 29223907)) (.spT (.lf 26570185 26570185) (.lf 29060133 29209717))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_190 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14907528 14907528) (.lf 16150378 16232442)) (.spT (.lf 14904646 14904646) (.lf 16150378 16232442))) (.lf 21423882 21423882)) (.spT (.spC (.spT (.lf 14901788 14901788) (.lf 16142496 16224560)) (.spT (.lf 14898954 14898954) (.lf 16142496 16224560))) (.lf 21415665 21415665))) (.spC (.spT (.lf 26638120 26638120) (.lf 29131157 29292477)) (.spT (.lf 26627904 26627904) (.lf 29116940 29278260)))) (.spT (.spC (.spT (.spC (.spT (.lf 14896143 14896143) (.lf 16142492 16224579)) (.spT (.lf 14893357 14893357) (.lf 16134614 16216701))) (.lf 21407587 21407587)) (.spT (.spC (.spT (.lf 14890594 14890594) (.lf 16137137 16216715)) (.spT (.lf 14887855 14887855) (.lf 16129253 16208831))) (.lf 21399645 21399645))) (.spC (.spT (.lf 26617859 26617859) (.lf 29102723 29264027)) (.spT (.lf 26607984 26607984) (.lf 29102723 29249816))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14885140 14885140) (.lf 16126743 16207590)) (.spT (.lf 14882449 14882449) (.lf 16126743 16207590))) (.lf 21391841 21391841)) (.spT (.spC (.spT (.lf 14879781 14879781) (.lf 16118869 16199719)) (.spT (.lf 14877137 14877137) (.lf 16118869 16199719))) (.lf 21384173 21384173))) (.spC (.spT (.lf 26598280 26598280) (.lf 29088526 29238142)) (.spT (.lf 26588746 26588746) (.lf 29074323 29223938)))) (.spT (.spC (.spT (.spC (.spT (.lf 14874517 14874517) (.lf 16118869 16191884)) (.spT (.lf 14871920 14871920) (.lf 16118869 16191884))) (.lf 21376641 21376641)) (.spT (.spC (.spT (.lf 14869347 14869347) (.lf 16111002 16189351)) (.spT (.lf 14866798 14866798) (.lf 16111002 16189351))) (.lf 21369245 21369245))) (.spC (.spT (.lf 26579381 26579381) (.lf 29074323 29223907)) (.spT (.lf 26570185 26570185) (.lf 29060133 29209717)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩) (by decide +kernel) c4_B0d_sub_190_p0 c4_B0d_sub_190_p1) c4_B0d_sub_190_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩) (by decide +kernel) c4_B0d_sub_190_p3 c4_B0d_sub_190_p4) c4_B0d_sub_190_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩) (by decide +kernel) c4_B0d_sub_190_p6 c4_B0d_sub_190_p7) c4_B0d_sub_190_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩) (by decide +kernel) c4_B0d_sub_190_p9 c4_B0d_sub_190_p10) c4_B0d_sub_190_p11)))

private theorem c4_B0d_sub_191_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14864272 14864272) (.lf 16111006 16181528)) (.spT (.lf 14861770 14861770) (.lf 16103143 16181528))) (.lf 21361985 21361985)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14859291 14859291) (.lf 16103139 16173670)) (.spT (.lf 14856836 14856836) (.lf 16103139 16173670))) (.lf 21354860 21354860)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26561158 26561158) (.lf 29060140 29195543)) (.spT (.lf 26552299 26552299) (.lf 29045958 29181360))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14854404 14854404) (.lf 16095280 16171153)) (.spT (.lf 14851996 14851996) (.lf 16095280 16171153))) (.lf 21347869 21347869)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14849611 14849611) (.lf 16095277 16163299)) (.spT (.lf 14847250 14847250) (.lf 16095277 16163299))) (.lf 21341014 21341014)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26543607 26543607) (.lf 29031775 29169689)) (.spT (.lf 26535083 26535083) (.lf 29031775 29169689))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14844911 14844911) (.lf 16087429 16156725)) (.spT (.lf 14842597 14842597) (.lf 16087429 16156725))) (.lf 21334293 21334293)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14840305 14840305) (.lf 16087425 16156725)) (.spT (.lf 14838037 14838037) (.lf 16079574 16148874))) (.lf 21327706 21327706)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26526726 26526726) (.lf 29017613 29151440)) (.spT (.lf 26518536 26518536) (.lf 29017613 29137271))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14835792 14835792) (.lf 16079578 16147346)) (.spT (.lf 14833570 14833570) (.lf 16079578 16147346))) (.lf 21321252 21321252)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14831371 14831371) (.lf 16079574 16139498)) (.spT (.lf 14829196 14829196) (.lf 16071726 16139498))) (.lf 21314932 21314932)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_191_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26510512 26510512) (.lf 29003451 29129695)) (.spT (.lf 26502654 26502654) (.lf 29003451 29129695))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_191 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14864272 14864272) (.lf 16111006 16181528)) (.spT (.lf 14861770 14861770) (.lf 16103143 16181528))) (.lf 21361985 21361985)) (.spT (.spC (.spT (.lf 14859291 14859291) (.lf 16103139 16173670)) (.spT (.lf 14856836 14856836) (.lf 16103139 16173670))) (.lf 21354860 21354860))) (.spC (.spT (.lf 26561158 26561158) (.lf 29060140 29195543)) (.spT (.lf 26552299 26552299) (.lf 29045958 29181360)))) (.spT (.spC (.spT (.spC (.spT (.lf 14854404 14854404) (.lf 16095280 16171153)) (.spT (.lf 14851996 14851996) (.lf 16095280 16171153))) (.lf 21347869 21347869)) (.spT (.spC (.spT (.lf 14849611 14849611) (.lf 16095277 16163299)) (.spT (.lf 14847250 14847250) (.lf 16095277 16163299))) (.lf 21341014 21341014))) (.spC (.spT (.lf 26543607 26543607) (.lf 29031775 29169689)) (.spT (.lf 26535083 26535083) (.lf 29031775 29169689))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14844911 14844911) (.lf 16087429 16156725)) (.spT (.lf 14842597 14842597) (.lf 16087429 16156725))) (.lf 21334293 21334293)) (.spT (.spC (.spT (.lf 14840305 14840305) (.lf 16087425 16156725)) (.spT (.lf 14838037 14838037) (.lf 16079574 16148874))) (.lf 21327706 21327706))) (.spC (.spT (.lf 26526726 26526726) (.lf 29017613 29151440)) (.spT (.lf 26518536 26518536) (.lf 29017613 29137271)))) (.spT (.spC (.spT (.spC (.spT (.lf 14835792 14835792) (.lf 16079578 16147346)) (.spT (.lf 14833570 14833570) (.lf 16079578 16147346))) (.lf 21321252 21321252)) (.spT (.spC (.spT (.lf 14831371 14831371) (.lf 16079574 16139498)) (.spT (.lf 14829196 14829196) (.lf 16071726 16139498))) (.lf 21314932 21314932))) (.spC (.spT (.lf 26510512 26510512) (.lf 29003451 29129695)) (.spT (.lf 26502654 26502654) (.lf 29003451 29129695)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩) (by decide +kernel) c4_B0d_sub_191_p0 c4_B0d_sub_191_p1) c4_B0d_sub_191_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩) (by decide +kernel) c4_B0d_sub_191_p3 c4_B0d_sub_191_p4) c4_B0d_sub_191_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩) (by decide +kernel) c4_B0d_sub_191_p6 c4_B0d_sub_191_p7) c4_B0d_sub_191_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩) (by decide +kernel) c4_B0d_sub_191_p9 c4_B0d_sub_191_p10) c4_B0d_sub_191_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14907528 14907528) (.lf 16150378 16232442)) (.spT (.lf 14904646 14904646) (.lf 16150378 16232442))) (.lf 21423882 21423882)) (.spT (.spC (.spT (.lf 14901788 14901788) (.lf 16142496 16224560)) (.spT (.lf 14898954 14898954) (.lf 16142496 16224560))) (.lf 21415665 21415665))) (.spC (.spT (.lf 26638120 26638120) (.lf 29131157 29292477)) (.spT (.lf 26627904 26627904) (.lf 29116940 29278260)))) (.spT (.spC (.spT (.spC (.spT (.lf 14896143 14896143) (.lf 16142492 16224579)) (.spT (.lf 14893357 14893357) (.lf 16134614 16216701))) (.lf 21407587 21407587)) (.spT (.spC (.spT (.lf 14890594 14890594) (.lf 16137137 16216715)) (.spT (.lf 14887855 14887855) (.lf 16129253 16208831))) (.lf 21399645 21399645))) (.spC (.spT (.lf 26617859 26617859) (.lf 29102723 29264027)) (.spT (.lf 26607984 26607984) (.lf 29102723 29249816))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14885140 14885140) (.lf 16126743 16207590)) (.spT (.lf 14882449 14882449) (.lf 16126743 16207590))) (.lf 21391841 21391841)) (.spT (.spC (.spT (.lf 14879781 14879781) (.lf 16118869 16199719)) (.spT (.lf 14877137 14877137) (.lf 16118869 16199719))) (.lf 21384173 21384173))) (.spC (.spT (.lf 26598280 26598280) (.lf 29088526 29238142)) (.spT (.lf 26588746 26588746) (.lf 29074323 29223938)))) (.spT (.spC (.spT (.spC (.spT (.lf 14874517 14874517) (.lf 16118869 16191884)) (.spT (.lf 14871920 14871920) (.lf 16118869 16191884))) (.lf 21376641 21376641)) (.spT (.spC (.spT (.lf 14869347 14869347) (.lf 16111002 16189351)) (.spT (.lf 14866798 14866798) (.lf 16111002 16189351))) (.lf 21369245 21369245))) (.spC (.spT (.lf 26579381 26579381) (.lf 29074323 29223907)) (.spT (.lf 26570185 26570185) (.lf 29060133 29209717)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14864272 14864272) (.lf 16111006 16181528)) (.spT (.lf 14861770 14861770) (.lf 16103143 16181528))) (.lf 21361985 21361985)) (.spT (.spC (.spT (.lf 14859291 14859291) (.lf 16103139 16173670)) (.spT (.lf 14856836 14856836) (.lf 16103139 16173670))) (.lf 21354860 21354860))) (.spC (.spT (.lf 26561158 26561158) (.lf 29060140 29195543)) (.spT (.lf 26552299 26552299) (.lf 29045958 29181360)))) (.spT (.spC (.spT (.spC (.spT (.lf 14854404 14854404) (.lf 16095280 16171153)) (.spT (.lf 14851996 14851996) (.lf 16095280 16171153))) (.lf 21347869 21347869)) (.spT (.spC (.spT (.lf 14849611 14849611) (.lf 16095277 16163299)) (.spT (.lf 14847250 14847250) (.lf 16095277 16163299))) (.lf 21341014 21341014))) (.spC (.spT (.lf 26543607 26543607) (.lf 29031775 29169689)) (.spT (.lf 26535083 26535083) (.lf 29031775 29169689))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14844911 14844911) (.lf 16087429 16156725)) (.spT (.lf 14842597 14842597) (.lf 16087429 16156725))) (.lf 21334293 21334293)) (.spT (.spC (.spT (.lf 14840305 14840305) (.lf 16087425 16156725)) (.spT (.lf 14838037 14838037) (.lf 16079574 16148874))) (.lf 21327706 21327706))) (.spC (.spT (.lf 26526726 26526726) (.lf 29017613 29151440)) (.spT (.lf 26518536 26518536) (.lf 29017613 29137271)))) (.spT (.spC (.spT (.spC (.spT (.lf 14835792 14835792) (.lf 16079578 16147346)) (.spT (.lf 14833570 14833570) (.lf 16079578 16147346))) (.lf 21321252 21321252)) (.spT (.spC (.spT (.lf 14831371 14831371) (.lf 16079574 16139498)) (.spT (.lf 14829196 14829196) (.lf 16071726 16139498))) (.lf 21314932 21314932))) (.spC (.spT (.lf 26510512 26510512) (.lf 29003451 29129695)) (.spT (.lf 26502654 26502654) (.lf 29003451 29129695)))))) = true) :=
  ⟨c4_B0d_sub_190, c4_B0d_sub_191⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P08_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:11:46.141564+00:00
-- url     : https://prove2.me/submissions/bd777146-7551-4186-9306-34a9d9341164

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

private theorem c4_B0a_sub_120_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 63434460 63434460) (.lf 68524653 69330579)) (.spT (.lf 63242067 63242067) (.lf 68357601 69130117))) (.spT (.lf 62959652 62959652) (.lf 68024279 68830205))) (.spC (.lf 89921688 91278941) (.lf 89921688 91278941))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_120_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62594243 62594243) (.lf 67627244 68435993)) (.spT (.lf 62241062 62241062) (.lf 67297677 68040512))) (.spC (.lf 89026761 90380414) (.lf 89399736 89399736))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_120_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61899583 61899583) (.lf 66950128 67695925)) (.spT (.lf 61569312 61569312) (.lf 66591932 67337729))) (.spC (.lf 88012154 89362845) (.lf 88012154 89362845))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_120_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61249780 61249780) (.lf 66235632 66994456)) (.spT (.lf 60940546 60940546) (.lf 65913161 66671984))) (.spC (.lf 87307422 88580006) (.lf 87702051 87702051))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_120_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60641193 60641193) (.lf 65589208 66331358)) (.spT (.lf 60351325 60351325) (.lf 65333499 66011723))) (.spC (.lf 86539613 87811590) (.lf 86935477 86935477))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_120_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60070568 60070568) (.lf 65015541 65706275)) (.spT (.lf 59798568 59798568) (.lf 64762069 65452803))) (.spC (.lf 85782706 86978228) (.lf 86218042 86218042))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_120_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59534988 59534988) (.lf 64459350 65152358)) (.spT (.lf 59279510 59279510) (.lf 64208413 64870054))) (.spC (.lf 85117709 86311450) (.lf 84951463 86145204))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_120_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59031830 59031830) (.lf 63926598 64584872)) (.spT (.lf 58791662 58791662) (.lf 63677614 64335888))) (.spC (.lf 84600178 85610425) (.spT (.lf 79691156 79691156) (.lf 84352326 85527807)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_120 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 63434460 63434460) (.lf 68524653 69330579)) (.spT (.lf 63242067 63242067) (.lf 68357601 69130117))) (.spT (.lf 62959652 62959652) (.lf 68024279 68830205))) (.spC (.lf 89921688 91278941) (.lf 89921688 91278941))) (.spT (.spC (.spT (.lf 62594243 62594243) (.lf 67627244 68435993)) (.spT (.lf 62241062 62241062) (.lf 67297677 68040512))) (.spC (.lf 89026761 90380414) (.lf 89399736 89399736)))) (.spC (.spT (.spC (.spT (.lf 61899583 61899583) (.lf 66950128 67695925)) (.spT (.lf 61569312 61569312) (.lf 66591932 67337729))) (.spC (.lf 88012154 89362845) (.lf 88012154 89362845))) (.spT (.spC (.spT (.lf 61249780 61249780) (.lf 66235632 66994456)) (.spT (.lf 60940546 60940546) (.lf 65913161 66671984))) (.spC (.lf 87307422 88580006) (.lf 87702051 87702051))))) (.spC (.spC (.spT (.spC (.spT (.lf 60641193 60641193) (.lf 65589208 66331358)) (.spT (.lf 60351325 60351325) (.lf 65333499 66011723))) (.spC (.lf 86539613 87811590) (.lf 86935477 86935477))) (.spT (.spC (.spT (.lf 60070568 60070568) (.lf 65015541 65706275)) (.spT (.lf 59798568 59798568) (.lf 64762069 65452803))) (.spC (.lf 85782706 86978228) (.lf 86218042 86218042)))) (.spC (.spT (.spC (.spT (.lf 59534988 59534988) (.lf 64459350 65152358)) (.spT (.lf 59279510 59279510) (.lf 64208413 64870054))) (.spC (.lf 85117709 86311450) (.lf 84951463 86145204))) (.spT (.spC (.spT (.lf 59031830 59031830) (.lf 63926598 64584872)) (.spT (.lf 58791662 58791662) (.lf 63677614 64335888))) (.spC (.lf 84600178 85610425) (.spT (.lf 79691156 79691156) (.lf 84352326 85527807))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B0a_sub_120_p0 c4_B0a_sub_120_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) c4_B0a_sub_120_p2 c4_B0a_sub_120_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) c4_B0a_sub_120_p4 c4_B0a_sub_120_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) c4_B0a_sub_120_p6 c4_B0a_sub_120_p7)))

private theorem c4_B0a_sub_121_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58558729 58558729) (.lf 63450536 64079117)) (.spT (.lf 58332774 58332774) (.lf 68729687 68729687))) (.spC (.lf 83970159 85009875) (.spT (.lf 79126601 79126601) (.lf 83724153 84845870)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_121_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58113547 58113547) (.lf 68485461 68485461)) (.spT (.lf 57900812 57900812) (.lf 68248627 68248627))) (.spC (.lf 83397821 84400715) (.spT (.lf 78596442 78596442) (.lf 83234935 84319272)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_121_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57694344 57694344) (.lf 68018929 68018929)) (.spT (.lf 57493929 57493929) (.lf 67796123 67796123))) (.spC (.spT (.lf 78343515 78343515) (.lf 82952364 84019835)) (.spT (.lf 78098318 78098318) (.lf 82750139 83777166)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_121_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57299361 57299361) (.lf 67579975 67579975)) (.spT (.lf 57110444 57110444) (.lf 67370262 67370262))) (.spC (.spT (.lf 77860590 77860590) (.lf 82467734 83533785)) (.spT (.lf 77630080 77630080) (.lf 82266692 83292534)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_121_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56926993 56926993) (.lf 67166772 67166772)) (.spT (.lf 56748828 56748828) (.lf 66969299 66969299))) (.spC (.spT (.lf 77406550 77406550) (.lf 82025141 83050143)) (.spT (.lf 77189770 77189770) (.lf 81785302 82810303)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_121_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56575779 56575779) (.lf 66777651 66777651)) (.spT (.lf 56407682 56407682) (.lf 66591641 66591641))) (.spC (.spT (.lf 76979523 76979523) (.lf 81545852 82579480)) (.spT (.lf 76775600 76775600) (.lf 81346960 82380588)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_121_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56244380 56244380) (.lf 66411090 66411090)) (.spT (.lf 56085725 56085725) (.lf 66235828 66235828))) (.spC (.spT (.lf 76577800 76577800) (.lf 81149145 82141599)) (.spT (.lf 76385932 76385932) (.lf 80951413 81943867)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_121_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55931571 55931571) (.lf 66065692 66065692)) (.spT (.lf 55781783 55781783) (.lf 65900525 65900525))) (.spC (.spT (.lf 76199813 76199813) (.lf 80753681 81744976)) (.spT (.lf 76019267 76019267) (.lf 80596267 81548208)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_121 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58558729 58558729) (.lf 63450536 64079117)) (.spT (.lf 58332774 58332774) (.lf 68729687 68729687))) (.spC (.lf 83970159 85009875) (.spT (.lf 79126601 79126601) (.lf 83724153 84845870)))) (.spT (.spC (.spT (.lf 58113547 58113547) (.lf 68485461 68485461)) (.spT (.lf 57900812 57900812) (.lf 68248627 68248627))) (.spC (.lf 83397821 84400715) (.spT (.lf 78596442 78596442) (.lf 83234935 84319272))))) (.spC (.spT (.spC (.spT (.lf 57694344 57694344) (.lf 68018929 68018929)) (.spT (.lf 57493929 57493929) (.lf 67796123 67796123))) (.spC (.spT (.lf 78343515 78343515) (.lf 82952364 84019835)) (.spT (.lf 78098318 78098318) (.lf 82750139 83777166)))) (.spT (.spC (.spT (.lf 57299361 57299361) (.lf 67579975 67579975)) (.spT (.lf 57110444 57110444) (.lf 67370262 67370262))) (.spC (.spT (.lf 77860590 77860590) (.lf 82467734 83533785)) (.spT (.lf 77630080 77630080) (.lf 82266692 83292534)))))) (.spC (.spC (.spT (.spC (.spT (.lf 56926993 56926993) (.lf 67166772 67166772)) (.spT (.lf 56748828 56748828) (.lf 66969299 66969299))) (.spC (.spT (.lf 77406550 77406550) (.lf 82025141 83050143)) (.spT (.lf 77189770 77189770) (.lf 81785302 82810303)))) (.spT (.spC (.spT (.lf 56575779 56575779) (.lf 66777651 66777651)) (.spT (.lf 56407682 56407682) (.lf 66591641 66591641))) (.spC (.spT (.lf 76979523 76979523) (.lf 81545852 82579480)) (.spT (.lf 76775600 76775600) (.lf 81346960 82380588))))) (.spC (.spT (.spC (.spT (.lf 56244380 56244380) (.lf 66411090 66411090)) (.spT (.lf 56085725 56085725) (.lf 66235828 66235828))) (.spC (.spT (.lf 76577800 76577800) (.lf 81149145 82141599)) (.spT (.lf 76385932 76385932) (.lf 80951413 81943867)))) (.spT (.spC (.spT (.lf 55931571 55931571) (.lf 66065692 66065692)) (.spT (.lf 55781783 55781783) (.lf 65900525 65900525))) (.spC (.spT (.lf 76199813 76199813) (.lf 80753681 81744976)) (.spT (.lf 76019267 76019267) (.lf 80596267 81548208))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) c4_B0a_sub_121_p0 c4_B0a_sub_121_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) c4_B0a_sub_121_p2 c4_B0a_sub_121_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) c4_B0a_sub_121_p4 c4_B0a_sub_121_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) c4_B0a_sub_121_p6 c4_B0a_sub_121_p7)))

private theorem c4_B0a_sub_122_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55636227 55636227) (.lf 65740176 65740176)) (.spT (.lf 55494778 55494778) (.lf 65584501 65584501))) (.spC (.spT (.lf 75844124 75844124) (.lf 80437482 81395768)) (.spT (.lf 75674225 75674225) (.lf 80241676 81199961)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_122_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55357314 55357314) (.lf 65433363 65433363)) (.spT (.lf 55223718 55223718) (.lf 65286628 65286628))) (.spC (.spT (.lf 75509412 75509412) (.lf 80084686 81042111)) (.spT (.lf 75349538 75349538) (.lf 79889738 80847163)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_122_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55093878 55093878) (.lf 65144168 65144168)) (.spT (.lf 54967686 54967686) (.lf 65005862 65005862))) (.spC (.spT (.lf 75194459 75194459) (.lf 79733606 80690173)) (.spT (.lf 75044037 75044037) (.lf 79578331 80534899)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_122_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54845040 54845040) (.lf 64871591 64871591)) (.spT (.lf 54725840 54725840) (.lf 64741241 64741241))) (.spC (.spT (.lf 74898141 74898141) (.lf 79422753 80378562)) (.spT (.lf 74756643 74756643) (.lf 79268084 80223893)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_122_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54609989 54609989) (.lf 64614705 64614705)) (.spT (.lf 54497396 54497396) (.lf 64491877 64491877))) (.spC (.spT (.lf 74619421 74619421) (.lf 79153042 80107833)) (.spT (.lf 74486357 74486357) (.lf 78998446 79953237)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_122_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54387973 54387973) (.lf 64372655 64372655)) (.spT (.lf 54281633 54281633) (.lf 64256944 64256944))) (.spC (.spT (.lf 74357338 74357338) (.lf 78883026 79837160)) (.spT (.lf 74232255 74232255) (.lf 78728958 79683092)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_122_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54178294 54178294) (.lf 64144649 64144649)) (.spT (.lf 54077877 54077877) (.lf 64035679 64035679))) (.spC (.spT (.lf 74111003 74111003) (.lf 78613987 79567465)) (.spT (.lf 73993481 73993481) (.lf 78460444 79413922)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_122_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53980306 53980306) (.lf 63929948 63929948)) (.spT (.lf 53885506 53885506) (.lf 63827372 63827372))) (.spC (.spT (.lf 73879590 73879590) (.lf 78383935 79331994)) (.spT (.lf 73769238 73769238) (.lf 78269171 79255484)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_122 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 55636227 55636227) (.lf 65740176 65740176)) (.spT (.lf 55494778 55494778) (.lf 65584501 65584501))) (.spC (.spT (.lf 75844124 75844124) (.lf 80437482 81395768)) (.spT (.lf 75674225 75674225) (.lf 80241676 81199961)))) (.spT (.spC (.spT (.lf 55357314 55357314) (.lf 65433363 65433363)) (.spT (.lf 55223718 55223718) (.lf 65286628 65286628))) (.spC (.spT (.lf 75509412 75509412) (.lf 80084686 81042111)) (.spT (.lf 75349538 75349538) (.lf 79889738 80847163))))) (.spC (.spT (.spC (.spT (.lf 55093878 55093878) (.lf 65144168 65144168)) (.spT (.lf 54967686 54967686) (.lf 65005862 65005862))) (.spC (.spT (.lf 75194459 75194459) (.lf 79733606 80690173)) (.spT (.lf 75044037 75044037) (.lf 79578331 80534899)))) (.spT (.spC (.spT (.lf 54845040 54845040) (.lf 64871591 64871591)) (.spT (.lf 54725840 54725840) (.lf 64741241 64741241))) (.spC (.spT (.lf 74898141 74898141) (.lf 79422753 80378562)) (.spT (.lf 74756643 74756643) (.lf 79268084 80223893)))))) (.spC (.spC (.spT (.spC (.spT (.lf 54609989 54609989) (.lf 64614705 64614705)) (.spT (.lf 54497396 54497396) (.lf 64491877 64491877))) (.spC (.spT (.lf 74619421 74619421) (.lf 79153042 80107833)) (.spT (.lf 74486357 74486357) (.lf 78998446 79953237)))) (.spT (.spC (.spT (.lf 54387973 54387973) (.lf 64372655 64372655)) (.spT (.lf 54281633 54281633) (.lf 64256944 64256944))) (.spC (.spT (.lf 74357338 74357338) (.lf 78883026 79837160)) (.spT (.lf 74232255 74232255) (.lf 78728958 79683092))))) (.spC (.spT (.spC (.spT (.lf 54178294 54178294) (.lf 64144649 64144649)) (.spT (.lf 54077877 54077877) (.lf 64035679 64035679))) (.spC (.spT (.lf 74111003 74111003) (.lf 78613987 79567465)) (.spT (.lf 73993481 73993481) (.lf 78460444 79413922)))) (.spT (.spC (.spT (.lf 53980306 53980306) (.lf 63929948 63929948)) (.spT (.lf 53885506 53885506) (.lf 63827372 63827372))) (.spC (.spT (.lf 73879590 73879590) (.lf 78383935 79331994)) (.spT (.lf 73769238 73769238) (.lf 78269171 79255484))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) c4_B0a_sub_122_p0 c4_B0a_sub_122_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) c4_B0a_sub_122_p2 c4_B0a_sub_122_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) c4_B0a_sub_122_p4 c4_B0a_sub_122_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) c4_B0a_sub_122_p6 c4_B0a_sub_122_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 63434460 63434460) (.lf 68524653 69330579)) (.spT (.lf 63242067 63242067) (.lf 68357601 69130117))) (.spT (.lf 62959652 62959652) (.lf 68024279 68830205))) (.spC (.lf 89921688 91278941) (.lf 89921688 91278941))) (.spT (.spC (.spT (.lf 62594243 62594243) (.lf 67627244 68435993)) (.spT (.lf 62241062 62241062) (.lf 67297677 68040512))) (.spC (.lf 89026761 90380414) (.lf 89399736 89399736)))) (.spC (.spT (.spC (.spT (.lf 61899583 61899583) (.lf 66950128 67695925)) (.spT (.lf 61569312 61569312) (.lf 66591932 67337729))) (.spC (.lf 88012154 89362845) (.lf 88012154 89362845))) (.spT (.spC (.spT (.lf 61249780 61249780) (.lf 66235632 66994456)) (.spT (.lf 60940546 60940546) (.lf 65913161 66671984))) (.spC (.lf 87307422 88580006) (.lf 87702051 87702051))))) (.spC (.spC (.spT (.spC (.spT (.lf 60641193 60641193) (.lf 65589208 66331358)) (.spT (.lf 60351325 60351325) (.lf 65333499 66011723))) (.spC (.lf 86539613 87811590) (.lf 86935477 86935477))) (.spT (.spC (.spT (.lf 60070568 60070568) (.lf 65015541 65706275)) (.spT (.lf 59798568 59798568) (.lf 64762069 65452803))) (.spC (.lf 85782706 86978228) (.lf 86218042 86218042)))) (.spC (.spT (.spC (.spT (.lf 59534988 59534988) (.lf 64459350 65152358)) (.spT (.lf 59279510 59279510) (.lf 64208413 64870054))) (.spC (.lf 85117709 86311450) (.lf 84951463 86145204))) (.spT (.spC (.spT (.lf 59031830 59031830) (.lf 63926598 64584872)) (.spT (.lf 58791662 58791662) (.lf 63677614 64335888))) (.spC (.lf 84600178 85610425) (.spT (.lf 79691156 79691156) (.lf 84352326 85527807))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58558729 58558729) (.lf 63450536 64079117)) (.spT (.lf 58332774 58332774) (.lf 68729687 68729687))) (.spC (.lf 83970159 85009875) (.spT (.lf 79126601 79126601) (.lf 83724153 84845870)))) (.spT (.spC (.spT (.lf 58113547 58113547) (.lf 68485461 68485461)) (.spT (.lf 57900812 57900812) (.lf 68248627 68248627))) (.spC (.lf 83397821 84400715) (.spT (.lf 78596442 78596442) (.lf 83234935 84319272))))) (.spC (.spT (.spC (.spT (.lf 57694344 57694344) (.lf 68018929 68018929)) (.spT (.lf 57493929 57493929) (.lf 67796123 67796123))) (.spC (.spT (.lf 78343515 78343515) (.lf 82952364 84019835)) (.spT (.lf 78098318 78098318) (.lf 82750139 83777166)))) (.spT (.spC (.spT (.lf 57299361 57299361) (.lf 67579975 67579975)) (.spT (.lf 57110444 57110444) (.lf 67370262 67370262))) (.spC (.spT (.lf 77860590 77860590) (.lf 82467734 83533785)) (.spT (.lf 77630080 77630080) (.lf 82266692 83292534)))))) (.spC (.spC (.spT (.spC (.spT (.lf 56926993 56926993) (.lf 67166772 67166772)) (.spT (.lf 56748828 56748828) (.lf 66969299 66969299))) (.spC (.spT (.lf 77406550 77406550) (.lf 82025141 83050143)) (.spT (.lf 77189770 77189770) (.lf 81785302 82810303)))) (.spT (.spC (.spT (.lf 56575779 56575779) (.lf 66777651 66777651)) (.spT (.lf 56407682 56407682) (.lf 66591641 66591641))) (.spC (.spT (.lf 76979523 76979523) (.lf 81545852 82579480)) (.spT (.lf 76775600 76775600) (.lf 81346960 82380588))))) (.spC (.spT (.spC (.spT (.lf 56244380 56244380) (.lf 66411090 66411090)) (.spT (.lf 56085725 56085725) (.lf 66235828 66235828))) (.spC (.spT (.lf 76577800 76577800) (.lf 81149145 82141599)) (.spT (.lf 76385932 76385932) (.lf 80951413 81943867)))) (.spT (.spC (.spT (.lf 55931571 55931571) (.lf 66065692 66065692)) (.spT (.lf 55781783 55781783) (.lf 65900525 65900525))) (.spC (.spT (.lf 76199813 76199813) (.lf 80753681 81744976)) (.spT (.lf 76019267 76019267) (.lf 80596267 81548208))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 55636227 55636227) (.lf 65740176 65740176)) (.spT (.lf 55494778 55494778) (.lf 65584501 65584501))) (.spC (.spT (.lf 75844124 75844124) (.lf 80437482 81395768)) (.spT (.lf 75674225 75674225) (.lf 80241676 81199961)))) (.spT (.spC (.spT (.lf 55357314 55357314) (.lf 65433363 65433363)) (.spT (.lf 55223718 55223718) (.lf 65286628 65286628))) (.spC (.spT (.lf 75509412 75509412) (.lf 80084686 81042111)) (.spT (.lf 75349538 75349538) (.lf 79889738 80847163))))) (.spC (.spT (.spC (.spT (.lf 55093878 55093878) (.lf 65144168 65144168)) (.spT (.lf 54967686 54967686) (.lf 65005862 65005862))) (.spC (.spT (.lf 75194459 75194459) (.lf 79733606 80690173)) (.spT (.lf 75044037 75044037) (.lf 79578331 80534899)))) (.spT (.spC (.spT (.lf 54845040 54845040) (.lf 64871591 64871591)) (.spT (.lf 54725840 54725840) (.lf 64741241 64741241))) (.spC (.spT (.lf 74898141 74898141) (.lf 79422753 80378562)) (.spT (.lf 74756643 74756643) (.lf 79268084 80223893)))))) (.spC (.spC (.spT (.spC (.spT (.lf 54609989 54609989) (.lf 64614705 64614705)) (.spT (.lf 54497396 54497396) (.lf 64491877 64491877))) (.spC (.spT (.lf 74619421 74619421) (.lf 79153042 80107833)) (.spT (.lf 74486357 74486357) (.lf 78998446 79953237)))) (.spT (.spC (.spT (.lf 54387973 54387973) (.lf 64372655 64372655)) (.spT (.lf 54281633 54281633) (.lf 64256944 64256944))) (.spC (.spT (.lf 74357338 74357338) (.lf 78883026 79837160)) (.spT (.lf 74232255 74232255) (.lf 78728958 79683092))))) (.spC (.spT (.spC (.spT (.lf 54178294 54178294) (.lf 64144649 64144649)) (.spT (.lf 54077877 54077877) (.lf 64035679 64035679))) (.spC (.spT (.lf 74111003 74111003) (.lf 78613987 79567465)) (.spT (.lf 73993481 73993481) (.lf 78460444 79413922)))) (.spT (.spC (.spT (.lf 53980306 53980306) (.lf 63929948 63929948)) (.spT (.lf 53885506 53885506) (.lf 63827372 63827372))) (.spC (.spT (.lf 73879590 73879590) (.lf 78383935 79331994)) (.spT (.lf 73769238 73769238) (.lf 78269171 79255484))))))) = true) :=
  ⟨c4_B0a_sub_120, c4_B0a_sub_121, c4_B0a_sub_122⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P07_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:21:14.954791+00:00
-- url     : https://prove2.me/submissions/d51a2c2c-6f80-45b9-a76d-75d67b8592a6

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

private theorem c4_B0a_sub_116_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 38693330 38693330) (.lf 41292892 41600939)) (.spT (.lf 38623572 38623572) (.lf 41212321 41520367))) (.lf 52422868 52422868)) (.spT (.spT (.lf 38520016 38520016) (.lf 41111812 41400028)) (.lf 52254489 52254489))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 38383922 38383922) (.lf 40971703 41260361)) (.spT (.lf 38250046 38250046) (.lf 40831868 41120526))) (.lf 52007233 52007233)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 38118340 38118340) (.lf 40706751 40998716)) (.spT (.lf 37988755 37988755) (.lf 40567956 40859920))) (.lf 51687151 51687151)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 37861246 37861246) (.lf 40424125 40741526)) (.spT (.lf 37735767 37735767) (.lf 40306041 40603762))) (.lf 51377593 51377593)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 37612275 37612275) (.lf 40189601 40479920)) (.spT (.lf 37490728 37490728) (.lf 40052636 40342954))) (.lf 51078107 51078107)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 37371084 37371084) (.lf 39915899 40214565)) (.spT (.lf 37253303 37253303) (.lf 39799186 40097852))) (.lf 50788268 50788268)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 37137346 37137346) (.lf 39682696 39973792)) (.spT (.lf 37023177 37023177) (.lf 39566665 39857760))) (.lf 50507673 50507673)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36910757 36910757) (.lf 39431634 39728315)) (.spT (.lf 36800051 36800051) (.lf 39316280 39612962))) (.lf 50235944 50235944)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36691025 36691025) (.lf 39215341 39508429)) (.spT (.lf 36583645 36583645) (.lf 39100677 39393764))) (.lf 49972721 49972721)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36477877 36477877) (.lf 38991465 39270931)) (.spT (.lf 36373690 36373690) (.lf 38877343 39175830))) (.lf 49717664 49717664)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36271052 36271052) (.lf 38777630 39071181)) (.spT (.lf 36169934 36169934) (.lf 38664190 38957741))) (.lf 49470451 49470451)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36070306 36070306) (.lf 38569960 38863742)) (.spT (.lf 35972138 35972138) (.lf 38475933 38750909))) (.lf 49230778 49230778)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35875403 35875403) (.lf 38376846 38652113)) (.spT (.lf 35780074 35780074) (.lf 38264633 38539900))) (.lf 48998355 48998355)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35686123 35686123) (.lf 38176490 38452064)) (.spT (.lf 35593526 35593526) (.lf 38083377 38358951))) (.lf 48772909 48772909)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p14 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35502256 35502256) (.lf 37985373 38261235)) (.spT (.lf 35412289 35412289) (.lf 37892771 38168633))) (.lf 48554178 48554178)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_116_p15 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35323602 35323602) (.lf 37800440 38076597)) (.spT (.lf 35236169 35236169) (.lf 37708288 37984446))) (.lf 48341914 48341914)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_116 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 38693330 38693330) (.lf 41292892 41600939)) (.spT (.lf 38623572 38623572) (.lf 41212321 41520367))) (.lf 52422868 52422868)) (.spT (.spT (.lf 38520016 38520016) (.lf 41111812 41400028)) (.lf 52254489 52254489))) (.spT (.spC (.spT (.lf 38383922 38383922) (.lf 40971703 41260361)) (.spT (.lf 38250046 38250046) (.lf 40831868 41120526))) (.lf 52007233 52007233))) (.spC (.spT (.spC (.spT (.lf 38118340 38118340) (.lf 40706751 40998716)) (.spT (.lf 37988755 37988755) (.lf 40567956 40859920))) (.lf 51687151 51687151)) (.spT (.spC (.spT (.lf 37861246 37861246) (.lf 40424125 40741526)) (.spT (.lf 37735767 37735767) (.lf 40306041 40603762))) (.lf 51377593 51377593)))) (.spC (.spC (.spT (.spC (.spT (.lf 37612275 37612275) (.lf 40189601 40479920)) (.spT (.lf 37490728 37490728) (.lf 40052636 40342954))) (.lf 51078107 51078107)) (.spT (.spC (.spT (.lf 37371084 37371084) (.lf 39915899 40214565)) (.spT (.lf 37253303 37253303) (.lf 39799186 40097852))) (.lf 50788268 50788268))) (.spC (.spT (.spC (.spT (.lf 37137346 37137346) (.lf 39682696 39973792)) (.spT (.lf 37023177 37023177) (.lf 39566665 39857760))) (.lf 50507673 50507673)) (.spT (.spC (.spT (.lf 36910757 36910757) (.lf 39431634 39728315)) (.spT (.lf 36800051 36800051) (.lf 39316280 39612962))) (.lf 50235944 50235944))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36691025 36691025) (.lf 39215341 39508429)) (.spT (.lf 36583645 36583645) (.lf 39100677 39393764))) (.lf 49972721 49972721)) (.spT (.spC (.spT (.lf 36477877 36477877) (.lf 38991465 39270931)) (.spT (.lf 36373690 36373690) (.lf 38877343 39175830))) (.lf 49717664 49717664))) (.spC (.spT (.spC (.spT (.lf 36271052 36271052) (.lf 38777630 39071181)) (.spT (.lf 36169934 36169934) (.lf 38664190 38957741))) (.lf 49470451 49470451)) (.spT (.spC (.spT (.lf 36070306 36070306) (.lf 38569960 38863742)) (.spT (.lf 35972138 35972138) (.lf 38475933 38750909))) (.lf 49230778 49230778)))) (.spC (.spC (.spT (.spC (.spT (.lf 35875403 35875403) (.lf 38376846 38652113)) (.spT (.lf 35780074 35780074) (.lf 38264633 38539900))) (.lf 48998355 48998355)) (.spT (.spC (.spT (.lf 35686123 35686123) (.lf 38176490 38452064)) (.spT (.lf 35593526 35593526) (.lf 38083377 38358951))) (.lf 48772909 48772909))) (.spC (.spT (.spC (.spT (.lf 35502256 35502256) (.lf 37985373 38261235)) (.spT (.lf 35412289 35412289) (.lf 37892771 38168633))) (.lf 48554178 48554178)) (.spT (.spC (.spT (.lf 35323602 35323602) (.lf 37800440 38076597)) (.spT (.lf 35236169 35236169) (.lf 37708288 37984446))) (.lf 48341914 48341914)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) c4_B0a_sub_116_p0 c4_B0a_sub_116_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B0a_sub_116_p2 c4_B0a_sub_116_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B0a_sub_116_p4 c4_B0a_sub_116_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B0a_sub_116_p6 c4_B0a_sub_116_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B0a_sub_116_p8 c4_B0a_sub_116_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B0a_sub_116_p10 c4_B0a_sub_116_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B0a_sub_116_p12 c4_B0a_sub_116_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B0a_sub_116_p14 c4_B0a_sub_116_p15))))

private theorem c4_B0a_sub_117_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35149970 35149970) (.lf 37613678 37890104)) (.spT (.lf 35064981 35064981) (.lf 37521937 37798364))) (.lf 48135883 48135883)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34981180 34981180) (.lf 37448706 37725396)) (.spT (.lf 34898547 34898547) (.lf 37357367 37634057))) (.lf 47935860 47935860)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34817060 34817060) (.lf 37279443 37556415)) (.spT (.lf 34736699 34736699) (.lf 37188606 37465578))) (.lf 47741633 47741633)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34657446 34657446) (.lf 37116007 37393212)) (.spT (.lf 34579279 34579279) (.lf 37025525 37302729))) (.lf 47552997 47552997)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34502181 34502181) (.lf 36953320 37230785)) (.spT (.lf 34426133 34426133) (.lf 36863234 37140699))) (.lf 47369759 47369759)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34351117 34351117) (.lf 36791306 37069001)) (.spT (.lf 34277115 34277115) (.lf 36719518 36997213))) (.lf 47191734 47191734)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34204111 34204111) (.lf 36642818 36920762)) (.spT (.lf 34132087 34132087) (.lf 36553532 36831477))) (.lf 47018746 47018746)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34061027 34061027) (.lf 36482226 36760370)) (.spT (.lf 33990916 33990916) (.lf 36411041 36689185))) (.lf 46850627 46850627)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33921737 33921737) (.lf 36340773 36619143)) (.spT (.lf 33853475 33853475) (.lf 36269864 36548235))) (.lf 46687215 46687215)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33786115 33786115) (.lf 36211767 36490356)) (.spT (.lf 33719643 33719643) (.lf 36141179 36419767))) (.lf 46528357 46528357)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33654043 33654043) (.lf 36058009 36336804)) (.spT (.lf 33589303 33589303) (.lf 36005215 36284010))) (.lf 46373907 46373907)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33525409 33525409) (.lf 35929964 36208975)) (.spT (.lf 33462346 33462346) (.lf 35859891 36138902))) (.lf 46223723 46223723)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33400102 33400102) (.lf 35807628 36086835)) (.spT (.lf 33338664 33338664) (.lf 35737794 36017001))) (.lf 46077670 46077670)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33278020 33278020) (.lf 35685469 35964844)) (.spT (.lf 33218156 33218156) (.lf 35615839 35895214))) (.lf 45935621 45935621)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p14 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33159062 33159062) (.lf 35563760 35838417)) (.spT (.lf 33100725 33100725) (.lf 35494367 35769024))) (.lf 45797450 45797450)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_117_p15 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33043133 33043133) (.lf 35442424 35717262)) (.spT (.lf 32986276 32986276) (.lf 35373234 35648073))) (.lf 45663041 45663041)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_117 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35149970 35149970) (.lf 37613678 37890104)) (.spT (.lf 35064981 35064981) (.lf 37521937 37798364))) (.lf 48135883 48135883)) (.spT (.spC (.spT (.lf 34981180 34981180) (.lf 37448706 37725396)) (.spT (.lf 34898547 34898547) (.lf 37357367 37634057))) (.lf 47935860 47935860))) (.spC (.spT (.spC (.spT (.lf 34817060 34817060) (.lf 37279443 37556415)) (.spT (.lf 34736699 34736699) (.lf 37188606 37465578))) (.lf 47741633 47741633)) (.spT (.spC (.spT (.lf 34657446 34657446) (.lf 37116007 37393212)) (.spT (.lf 34579279 34579279) (.lf 37025525 37302729))) (.lf 47552997 47552997)))) (.spC (.spC (.spT (.spC (.spT (.lf 34502181 34502181) (.lf 36953320 37230785)) (.spT (.lf 34426133 34426133) (.lf 36863234 37140699))) (.lf 47369759 47369759)) (.spT (.spC (.spT (.lf 34351117 34351117) (.lf 36791306 37069001)) (.spT (.lf 34277115 34277115) (.lf 36719518 36997213))) (.lf 47191734 47191734))) (.spC (.spT (.spC (.spT (.lf 34204111 34204111) (.lf 36642818 36920762)) (.spT (.lf 34132087 34132087) (.lf 36553532 36831477))) (.lf 47018746 47018746)) (.spT (.spC (.spT (.lf 34061027 34061027) (.lf 36482226 36760370)) (.spT (.lf 33990916 33990916) (.lf 36411041 36689185))) (.lf 46850627 46850627))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33921737 33921737) (.lf 36340773 36619143)) (.spT (.lf 33853475 33853475) (.lf 36269864 36548235))) (.lf 46687215 46687215)) (.spT (.spC (.spT (.lf 33786115 33786115) (.lf 36211767 36490356)) (.spT (.lf 33719643 33719643) (.lf 36141179 36419767))) (.lf 46528357 46528357))) (.spC (.spT (.spC (.spT (.lf 33654043 33654043) (.lf 36058009 36336804)) (.spT (.lf 33589303 33589303) (.lf 36005215 36284010))) (.lf 46373907 46373907)) (.spT (.spC (.spT (.lf 33525409 33525409) (.lf 35929964 36208975)) (.spT (.lf 33462346 33462346) (.lf 35859891 36138902))) (.lf 46223723 46223723)))) (.spC (.spC (.spT (.spC (.spT (.lf 33400102 33400102) (.lf 35807628 36086835)) (.spT (.lf 33338664 33338664) (.lf 35737794 36017001))) (.lf 46077670 46077670)) (.spT (.spC (.spT (.lf 33278020 33278020) (.lf 35685469 35964844)) (.spT (.lf 33218156 33218156) (.lf 35615839 35895214))) (.lf 45935621 45935621))) (.spC (.spT (.spC (.spT (.lf 33159062 33159062) (.lf 35563760 35838417)) (.spT (.lf 33100725 33100725) (.lf 35494367 35769024))) (.lf 45797450 45797450)) (.spT (.spC (.spT (.lf 33043133 33043133) (.lf 35442424 35717262)) (.spT (.lf 32986276 32986276) (.lf 35373234 35648073))) (.lf 45663041 45663041)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B0a_sub_117_p0 c4_B0a_sub_117_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B0a_sub_117_p2 c4_B0a_sub_117_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B0a_sub_117_p4 c4_B0a_sub_117_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B0a_sub_117_p6 c4_B0a_sub_117_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B0a_sub_117_p8 c4_B0a_sub_117_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B0a_sub_117_p10 c4_B0a_sub_117_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B0a_sub_117_p12 c4_B0a_sub_117_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B0a_sub_117_p14 c4_B0a_sub_117_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 38693330 38693330) (.lf 41292892 41600939)) (.spT (.lf 38623572 38623572) (.lf 41212321 41520367))) (.lf 52422868 52422868)) (.spT (.spT (.lf 38520016 38520016) (.lf 41111812 41400028)) (.lf 52254489 52254489))) (.spT (.spC (.spT (.lf 38383922 38383922) (.lf 40971703 41260361)) (.spT (.lf 38250046 38250046) (.lf 40831868 41120526))) (.lf 52007233 52007233))) (.spC (.spT (.spC (.spT (.lf 38118340 38118340) (.lf 40706751 40998716)) (.spT (.lf 37988755 37988755) (.lf 40567956 40859920))) (.lf 51687151 51687151)) (.spT (.spC (.spT (.lf 37861246 37861246) (.lf 40424125 40741526)) (.spT (.lf 37735767 37735767) (.lf 40306041 40603762))) (.lf 51377593 51377593)))) (.spC (.spC (.spT (.spC (.spT (.lf 37612275 37612275) (.lf 40189601 40479920)) (.spT (.lf 37490728 37490728) (.lf 40052636 40342954))) (.lf 51078107 51078107)) (.spT (.spC (.spT (.lf 37371084 37371084) (.lf 39915899 40214565)) (.spT (.lf 37253303 37253303) (.lf 39799186 40097852))) (.lf 50788268 50788268))) (.spC (.spT (.spC (.spT (.lf 37137346 37137346) (.lf 39682696 39973792)) (.spT (.lf 37023177 37023177) (.lf 39566665 39857760))) (.lf 50507673 50507673)) (.spT (.spC (.spT (.lf 36910757 36910757) (.lf 39431634 39728315)) (.spT (.lf 36800051 36800051) (.lf 39316280 39612962))) (.lf 50235944 50235944))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36691025 36691025) (.lf 39215341 39508429)) (.spT (.lf 36583645 36583645) (.lf 39100677 39393764))) (.lf 49972721 49972721)) (.spT (.spC (.spT (.lf 36477877 36477877) (.lf 38991465 39270931)) (.spT (.lf 36373690 36373690) (.lf 38877343 39175830))) (.lf 49717664 49717664))) (.spC (.spT (.spC (.spT (.lf 36271052 36271052) (.lf 38777630 39071181)) (.spT (.lf 36169934 36169934) (.lf 38664190 38957741))) (.lf 49470451 49470451)) (.spT (.spC (.spT (.lf 36070306 36070306) (.lf 38569960 38863742)) (.spT (.lf 35972138 35972138) (.lf 38475933 38750909))) (.lf 49230778 49230778)))) (.spC (.spC (.spT (.spC (.spT (.lf 35875403 35875403) (.lf 38376846 38652113)) (.spT (.lf 35780074 35780074) (.lf 38264633 38539900))) (.lf 48998355 48998355)) (.spT (.spC (.spT (.lf 35686123 35686123) (.lf 38176490 38452064)) (.spT (.lf 35593526 35593526) (.lf 38083377 38358951))) (.lf 48772909 48772909))) (.spC (.spT (.spC (.spT (.lf 35502256 35502256) (.lf 37985373 38261235)) (.spT (.lf 35412289 35412289) (.lf 37892771 38168633))) (.lf 48554178 48554178)) (.spT (.spC (.spT (.lf 35323602 35323602) (.lf 37800440 38076597)) (.spT (.lf 35236169 35236169) (.lf 37708288 37984446))) (.lf 48341914 48341914)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35149970 35149970) (.lf 37613678 37890104)) (.spT (.lf 35064981 35064981) (.lf 37521937 37798364))) (.lf 48135883 48135883)) (.spT (.spC (.spT (.lf 34981180 34981180) (.lf 37448706 37725396)) (.spT (.lf 34898547 34898547) (.lf 37357367 37634057))) (.lf 47935860 47935860))) (.spC (.spT (.spC (.spT (.lf 34817060 34817060) (.lf 37279443 37556415)) (.spT (.lf 34736699 34736699) (.lf 37188606 37465578))) (.lf 47741633 47741633)) (.spT (.spC (.spT (.lf 34657446 34657446) (.lf 37116007 37393212)) (.spT (.lf 34579279 34579279) (.lf 37025525 37302729))) (.lf 47552997 47552997)))) (.spC (.spC (.spT (.spC (.spT (.lf 34502181 34502181) (.lf 36953320 37230785)) (.spT (.lf 34426133 34426133) (.lf 36863234 37140699))) (.lf 47369759 47369759)) (.spT (.spC (.spT (.lf 34351117 34351117) (.lf 36791306 37069001)) (.spT (.lf 34277115 34277115) (.lf 36719518 36997213))) (.lf 47191734 47191734))) (.spC (.spT (.spC (.spT (.lf 34204111 34204111) (.lf 36642818 36920762)) (.spT (.lf 34132087 34132087) (.lf 36553532 36831477))) (.lf 47018746 47018746)) (.spT (.spC (.spT (.lf 34061027 34061027) (.lf 36482226 36760370)) (.spT (.lf 33990916 33990916) (.lf 36411041 36689185))) (.lf 46850627 46850627))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33921737 33921737) (.lf 36340773 36619143)) (.spT (.lf 33853475 33853475) (.lf 36269864 36548235))) (.lf 46687215 46687215)) (.spT (.spC (.spT (.lf 33786115 33786115) (.lf 36211767 36490356)) (.spT (.lf 33719643 33719643) (.lf 36141179 36419767))) (.lf 46528357 46528357))) (.spC (.spT (.spC (.spT (.lf 33654043 33654043) (.lf 36058009 36336804)) (.spT (.lf 33589303 33589303) (.lf 36005215 36284010))) (.lf 46373907 46373907)) (.spT (.spC (.spT (.lf 33525409 33525409) (.lf 35929964 36208975)) (.spT (.lf 33462346 33462346) (.lf 35859891 36138902))) (.lf 46223723 46223723)))) (.spC (.spC (.spT (.spC (.spT (.lf 33400102 33400102) (.lf 35807628 36086835)) (.spT (.lf 33338664 33338664) (.lf 35737794 36017001))) (.lf 46077670 46077670)) (.spT (.spC (.spT (.lf 33278020 33278020) (.lf 35685469 35964844)) (.spT (.lf 33218156 33218156) (.lf 35615839 35895214))) (.lf 45935621 45935621))) (.spC (.spT (.spC (.spT (.lf 33159062 33159062) (.lf 35563760 35838417)) (.spT (.lf 33100725 33100725) (.lf 35494367 35769024))) (.lf 45797450 45797450)) (.spT (.spC (.spT (.lf 33043133 33043133) (.lf 35442424 35717262)) (.spT (.lf 32986276 32986276) (.lf 35373234 35648073))) (.lf 45663041 45663041)))))) = true) :=
  ⟨c4_B0a_sub_116, c4_B0a_sub_117⟩

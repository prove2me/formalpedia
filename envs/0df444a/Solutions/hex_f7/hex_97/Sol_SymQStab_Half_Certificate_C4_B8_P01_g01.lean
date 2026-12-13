-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:56.360027+00:00
-- url     : https://prove2.me/submissions/6c7b0f86-70e1-4081-862f-3b6fcd0b8faa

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_37_p0 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10759310 17438066) (.lf 12992375 21041420)) (.spT (.lf 10738378 17381884) (.lf 12967098 20978227))) (.lf 17437401 28248955)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p1 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10707969 17292975) (.lf 12930377 20929643)) (.spT (.lf 10687297 17225109) (.lf 12905415 20854757))) (.lf 17403377 28146882)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p2 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10666444 17194373) (.lf 12880234 20816939)) (.spT (.lf 10595596 17139096) (.lf 12855321 20754655))) (.lf 17369419 28045009)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p3 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10585059 17049450) (.lf 12842536 20711579)) (.spT (.lf 10559466 16989993) (.lf 12811485 20643268))) (.lf 17318581 27943334)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p4 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10533723 16942610) (.lf 12780252 20586979)) (.spT (.lf 10473632 16846686) (.lf 12767856 20537395))) (.lf 17284739 27841790)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p5 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10453195 16808568) (.lf 12742943 20492075)) (.spT (.lf 10427824 16755650) (.lf 12712013 20430216))) (.lf 17251012 27757474)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p6 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10412541 16711360) (.lf 12693383 20380542)) (.spT (.lf 10392283 16656761) (.lf 12668688 20318803))) (.lf 17217352 27656459)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p7 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10372006 16620195) (.lf 12643969 20275092)) (.spT (.lf 10351787 16578025) (.lf 12619322 20225797))) (.lf 17183757 27572472)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p8 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10336680 16540130) (.lf 12600905 20182579)) (.spT (.lf 10316501 16491892) (.lf 12576306 20127231))) (.lf 17150305 27471903)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p9 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10301386 16452373) (.lf 12557881 20082385)) (.spT (.lf 10281247 16410367) (.lf 12533330 20033283))) (.lf 17116808 27388162)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p10 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10261176 16372674) (.lf 12508862 19988517)) (.spT (.lf 10192309 16281983) (.lf 12484359 19939510))) (.lf 17083393 27304534)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p11 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10182404 16236591) (.lf 12472227 19890564)) (.spT (.lf 10162439 16158449) (.lf 12447772 19853881))) (.lf 17050060 27204534)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p12 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10094675 16106207) (.lf 12424215 19794646)) (.spT (.lf 10109097 16073538) (.lf 12412129 19758388))) (.lf 17033458 27137881)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p13 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10089372 16036031) (.lf 12387910 19713692)) (.spT (.lf 10045576 15970796) (.lf 12363786 19665443))) (.lf 17000222 27054791)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p14 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10035768 15929966) (.lf 12351715 19621006)) (.spT (.lf 10016205 15870948) (.lf 12327637 19578871))) (.lf 16967071 26971867)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_37_p15 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9996657 15832515) (.lf 12303578 19533201)) (.spT (.lf 9982006 15795865) (.lf 12285546 19491127))) (.lf 16942229 26897341)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_37 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10759310 17438066) (.lf 12992375 21041420)) (.spT (.lf 10738378 17381884) (.lf 12967098 20978227))) (.lf 17437401 28248955)) (.spT (.spC (.spT (.lf 10707969 17292975) (.lf 12930377 20929643)) (.spT (.lf 10687297 17225109) (.lf 12905415 20854757))) (.lf 17403377 28146882))) (.spC (.spT (.spC (.spT (.lf 10666444 17194373) (.lf 12880234 20816939)) (.spT (.lf 10595596 17139096) (.lf 12855321 20754655))) (.lf 17369419 28045009)) (.spT (.spC (.spT (.lf 10585059 17049450) (.lf 12842536 20711579)) (.spT (.lf 10559466 16989993) (.lf 12811485 20643268))) (.lf 17318581 27943334)))) (.spC (.spC (.spT (.spC (.spT (.lf 10533723 16942610) (.lf 12780252 20586979)) (.spT (.lf 10473632 16846686) (.lf 12767856 20537395))) (.lf 17284739 27841790)) (.spT (.spC (.spT (.lf 10453195 16808568) (.lf 12742943 20492075)) (.spT (.lf 10427824 16755650) (.lf 12712013 20430216))) (.lf 17251012 27757474))) (.spC (.spT (.spC (.spT (.lf 10412541 16711360) (.lf 12693383 20380542)) (.spT (.lf 10392283 16656761) (.lf 12668688 20318803))) (.lf 17217352 27656459)) (.spT (.spC (.spT (.lf 10372006 16620195) (.lf 12643969 20275092)) (.spT (.lf 10351787 16578025) (.lf 12619322 20225797))) (.lf 17183757 27572472))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10336680 16540130) (.lf 12600905 20182579)) (.spT (.lf 10316501 16491892) (.lf 12576306 20127231))) (.lf 17150305 27471903)) (.spT (.spC (.spT (.lf 10301386 16452373) (.lf 12557881 20082385)) (.spT (.lf 10281247 16410367) (.lf 12533330 20033283))) (.lf 17116808 27388162))) (.spC (.spT (.spC (.spT (.lf 10261176 16372674) (.lf 12508862 19988517)) (.spT (.lf 10192309 16281983) (.lf 12484359 19939510))) (.lf 17083393 27304534)) (.spT (.spC (.spT (.lf 10182404 16236591) (.lf 12472227 19890564)) (.spT (.lf 10162439 16158449) (.lf 12447772 19853881))) (.lf 17050060 27204534)))) (.spC (.spC (.spT (.spC (.spT (.lf 10094675 16106207) (.lf 12424215 19794646)) (.spT (.lf 10109097 16073538) (.lf 12412129 19758388))) (.lf 17033458 27137881)) (.spT (.spC (.spT (.lf 10089372 16036031) (.lf 12387910 19713692)) (.spT (.lf 10045576 15970796) (.lf 12363786 19665443))) (.lf 17000222 27054791))) (.spC (.spT (.spC (.spT (.lf 10035768 15929966) (.lf 12351715 19621006)) (.spT (.lf 10016205 15870948) (.lf 12327637 19578871))) (.lf 16967071 26971867)) (.spT (.spC (.spT (.lf 9996657 15832515) (.lf 12303578 19533201)) (.spT (.lf 9982006 15795865) (.lf 12285546 19491127))) (.lf 16942229 26897341)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B8_sub_37_p0 c4_B8_sub_37_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B8_sub_37_p2 c4_B8_sub_37_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B8_sub_37_p4 c4_B8_sub_37_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B8_sub_37_p6 c4_B8_sub_37_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B8_sub_37_p8 c4_B8_sub_37_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B8_sub_37_p10 c4_B8_sub_37_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B8_sub_37_p12 c4_B8_sub_37_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B8_sub_37_p14 c4_B8_sub_37_p15))))

private theorem c4_B8_sub_38_p0 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9920146 15757894) (.lf 12268394 19447997)) (.spT (.lf 9905586 15721295) (.lf 12250387 19405982))) (.lf 16918575 26825865)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p1 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9843319 15634810) (.lf 12232474 19361892)) (.spT (.lf 9833678 15608508) (.lf 12220493 19331940))) (.lf 16885563 26743335)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p2 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9814462 15569098) (.lf 12196613 19285254)) (.spT (.lf 9795199 15528515) (.lf 12172675 19237377))) (.lf 16869105 26677456)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p3 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9785079 15499129) (.lf 12160099 19204159)) (.spT (.lf 9766061 15459060) (.lf 12136464 19156889))) (.lf 16836190 26595168)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p4 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9751792 15421572) (.lf 12118732 19113999)) (.spT (.lf 9742297 15342475) (.lf 12106932 19078598))) (.lf 16811592 26529610)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p5 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9728033 15316782) (.lf 12089206 19047435)) (.spT (.lf 9713810 15280996) (.lf 12071531 19006195))) (.lf 16786977 26463972)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p6 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9699579 15245762) (.lf 12053846 18965504)) (.spT (.lf 9685371 15215897) (.lf 12036189 18930190))) (.lf 16770568 26398333)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p7 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9628955 15180329) (.lf 12024452 18891000)) (.spT (.lf 9657009 15152322) (.lf 12000944 18855738))) (.lf 16746025 26324706)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p8 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9596162 15068723) (.lf 11983500 18813567)) (.spT (.lf 9586763 15037180) (.lf 11971763 18778356))) (.lf 16721685 26259943)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p9 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9577406 15004769) (.lf 11960078 18742293)) (.spT (.lf 9558627 14988646) (.lf 11936627 18718842))) (.lf 16705363 26194655)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p10 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9544641 14939875) (.lf 11919161 18664613)) (.spT (.lf 9544641 14916458) (.lf 11919161 18641196))) (.lf 16680921 26129488)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p11 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9525958 14885768) (.lf 11895830 18603215)) (.spT (.lf 9460848 14811611) (.lf 11872436 18568124))) (.lf 16664639 26072501)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p12 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9460925 14785361) (.lf 11872533 18541904)) (.spT (.lf 9442301 14746013) (.lf 11849162 18495162))) (.lf 16648372 26015585)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p13 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9432721 14729564) (.lf 11837140 18474909)) (.spT (.lf 9423625 14698931) (.lf 11825725 18440665))) (.lf 16623997 25950584)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p14 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9405337 14668104) (.lf 11802776 18402576)) (.spT (.lf 9396250 14591441) (.lf 11791372 18368365))) (.lf 16607767 25893759)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_38_p15 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9387078 14568521) (.lf 11779863 18341759)) (.spT (.lf 9368921 14541642) (.lf 11757078 18307581))) (.lf 16591556 25837022)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_38 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9920146 15757894) (.lf 12268394 19447997)) (.spT (.lf 9905586 15721295) (.lf 12250387 19405982))) (.lf 16918575 26825865)) (.spT (.spC (.spT (.lf 9843319 15634810) (.lf 12232474 19361892)) (.spT (.lf 9833678 15608508) (.lf 12220493 19331940))) (.lf 16885563 26743335))) (.spC (.spT (.spC (.spT (.lf 9814462 15569098) (.lf 12196613 19285254)) (.spT (.lf 9795199 15528515) (.lf 12172675 19237377))) (.lf 16869105 26677456)) (.spT (.spC (.spT (.lf 9785079 15499129) (.lf 12160099 19204159)) (.spT (.lf 9766061 15459060) (.lf 12136464 19156889))) (.lf 16836190 26595168)))) (.spC (.spC (.spT (.spC (.spT (.lf 9751792 15421572) (.lf 12118732 19113999)) (.spT (.lf 9742297 15342475) (.lf 12106932 19078598))) (.lf 16811592 26529610)) (.spT (.spC (.spT (.lf 9728033 15316782) (.lf 12089206 19047435)) (.spT (.lf 9713810 15280996) (.lf 12071531 19006195))) (.lf 16786977 26463972))) (.spC (.spT (.spC (.spT (.lf 9699579 15245762) (.lf 12053846 18965504)) (.spT (.lf 9685371 15215897) (.lf 12036189 18930190))) (.lf 16770568 26398333)) (.spT (.spC (.spT (.lf 9628955 15180329) (.lf 12024452 18891000)) (.spT (.lf 9657009 15152322) (.lf 12000944 18855738))) (.lf 16746025 26324706))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9596162 15068723) (.lf 11983500 18813567)) (.spT (.lf 9586763 15037180) (.lf 11971763 18778356))) (.lf 16721685 26259943)) (.spT (.spC (.spT (.lf 9577406 15004769) (.lf 11960078 18742293)) (.spT (.lf 9558627 14988646) (.lf 11936627 18718842))) (.lf 16705363 26194655))) (.spC (.spT (.spC (.spT (.lf 9544641 14939875) (.lf 11919161 18664613)) (.spT (.lf 9544641 14916458) (.lf 11919161 18641196))) (.lf 16680921 26129488)) (.spT (.spC (.spT (.lf 9525958 14885768) (.lf 11895830 18603215)) (.spT (.lf 9460848 14811611) (.lf 11872436 18568124))) (.lf 16664639 26072501)))) (.spC (.spC (.spT (.spC (.spT (.lf 9460925 14785361) (.lf 11872533 18541904)) (.spT (.lf 9442301 14746013) (.lf 11849162 18495162))) (.lf 16648372 26015585)) (.spT (.spC (.spT (.lf 9432721 14729564) (.lf 11837140 18474909)) (.spT (.lf 9423625 14698931) (.lf 11825725 18440665))) (.lf 16623997 25950584))) (.spC (.spT (.spC (.spT (.lf 9405337 14668104) (.lf 11802776 18402576)) (.spT (.lf 9396250 14591441) (.lf 11791372 18368365))) (.lf 16607767 25893759)) (.spT (.spC (.spT (.lf 9387078 14568521) (.lf 11779863 18341759)) (.spT (.lf 9368921 14541642) (.lf 11757078 18307581))) (.lf 16591556 25837022)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B8_sub_38_p0 c4_B8_sub_38_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B8_sub_38_p2 c4_B8_sub_38_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B8_sub_38_p4 c4_B8_sub_38_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B8_sub_38_p6 c4_B8_sub_38_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B8_sub_38_p8 c4_B8_sub_38_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B8_sub_38_p10 c4_B8_sub_38_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B8_sub_38_p12 c4_B8_sub_38_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) c4_B8_sub_38_p14 c4_B8_sub_38_p15))))

private theorem c4_B8_sub_39_p0 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35727430 60971823) (.lf 35727430 60971823)) (.spC (.lf 35588142 60275382) (.lf 35588142 60275382))) (.spC (.spC (.lf 35449565 59616879) (.lf 35449565 59616879)) (.spC (.lf 35380395 59063520) (.lf 35380395 59063520)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_39_p1 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35312334 58586280) (.lf 35312334 58586280)) (.spC (.lf 35277883 58138416) (.lf 35277883 58138416))) (.spC (.spC (.lf 35277883 57793905) (.lf 35277883 57793905)) (.spC (.lf 35277883 57449395) (.lf 35277883 57449395)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_39_p2 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35294285 57176942) (.lf 35294285 57176942)) (.spC (.lf 35346011 56918313) (.lf 35346011 56918313))) (.spC (.spC (.lf 35397889 56710886) (.lf 35397889 56710886)) (.spC (.lf 35449767 56520668) (.lf 35449767 56520668)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_39_p3 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35535808 56347571) (.lf 35535808 56347571)) (.spC (.lf 35622692 56208556) (.lf 35622692 56208556))) (.spC (.spC (.lf 35727294 56103920) (.lf 35727294 56103920)) (.spC (.lf 35814604 55981686) (.lf 35814604 55981686)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_39 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35727430 60971823) (.lf 35727430 60971823)) (.spC (.lf 35588142 60275382) (.lf 35588142 60275382))) (.spC (.spC (.lf 35449565 59616879) (.lf 35449565 59616879)) (.spC (.lf 35380395 59063520) (.lf 35380395 59063520)))) (.spC (.spC (.spC (.lf 35312334 58586280) (.lf 35312334 58586280)) (.spC (.lf 35277883 58138416) (.lf 35277883 58138416))) (.spC (.spC (.lf 35277883 57793905) (.lf 35277883 57793905)) (.spC (.lf 35277883 57449395) (.lf 35277883 57449395))))) (.spC (.spC (.spC (.spC (.lf 35294285 57176942) (.lf 35294285 57176942)) (.spC (.lf 35346011 56918313) (.lf 35346011 56918313))) (.spC (.spC (.lf 35397889 56710886) (.lf 35397889 56710886)) (.spC (.lf 35449767 56520668) (.lf 35449767 56520668)))) (.spC (.spC (.spC (.lf 35535808 56347571) (.lf 35535808 56347571)) (.spC (.lf 35622692 56208556) (.lf 35622692 56208556))) (.spC (.spC (.lf 35727294 56103920) (.lf 35727294 56103920)) (.spC (.lf 35814604 55981686) (.lf 35814604 55981686)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B8_sub_39_p0 c4_B8_sub_39_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B8_sub_39_p2 c4_B8_sub_39_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10759310 17438066) (.lf 12992375 21041420)) (.spT (.lf 10738378 17381884) (.lf 12967098 20978227))) (.lf 17437401 28248955)) (.spT (.spC (.spT (.lf 10707969 17292975) (.lf 12930377 20929643)) (.spT (.lf 10687297 17225109) (.lf 12905415 20854757))) (.lf 17403377 28146882))) (.spC (.spT (.spC (.spT (.lf 10666444 17194373) (.lf 12880234 20816939)) (.spT (.lf 10595596 17139096) (.lf 12855321 20754655))) (.lf 17369419 28045009)) (.spT (.spC (.spT (.lf 10585059 17049450) (.lf 12842536 20711579)) (.spT (.lf 10559466 16989993) (.lf 12811485 20643268))) (.lf 17318581 27943334)))) (.spC (.spC (.spT (.spC (.spT (.lf 10533723 16942610) (.lf 12780252 20586979)) (.spT (.lf 10473632 16846686) (.lf 12767856 20537395))) (.lf 17284739 27841790)) (.spT (.spC (.spT (.lf 10453195 16808568) (.lf 12742943 20492075)) (.spT (.lf 10427824 16755650) (.lf 12712013 20430216))) (.lf 17251012 27757474))) (.spC (.spT (.spC (.spT (.lf 10412541 16711360) (.lf 12693383 20380542)) (.spT (.lf 10392283 16656761) (.lf 12668688 20318803))) (.lf 17217352 27656459)) (.spT (.spC (.spT (.lf 10372006 16620195) (.lf 12643969 20275092)) (.spT (.lf 10351787 16578025) (.lf 12619322 20225797))) (.lf 17183757 27572472))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10336680 16540130) (.lf 12600905 20182579)) (.spT (.lf 10316501 16491892) (.lf 12576306 20127231))) (.lf 17150305 27471903)) (.spT (.spC (.spT (.lf 10301386 16452373) (.lf 12557881 20082385)) (.spT (.lf 10281247 16410367) (.lf 12533330 20033283))) (.lf 17116808 27388162))) (.spC (.spT (.spC (.spT (.lf 10261176 16372674) (.lf 12508862 19988517)) (.spT (.lf 10192309 16281983) (.lf 12484359 19939510))) (.lf 17083393 27304534)) (.spT (.spC (.spT (.lf 10182404 16236591) (.lf 12472227 19890564)) (.spT (.lf 10162439 16158449) (.lf 12447772 19853881))) (.lf 17050060 27204534)))) (.spC (.spC (.spT (.spC (.spT (.lf 10094675 16106207) (.lf 12424215 19794646)) (.spT (.lf 10109097 16073538) (.lf 12412129 19758388))) (.lf 17033458 27137881)) (.spT (.spC (.spT (.lf 10089372 16036031) (.lf 12387910 19713692)) (.spT (.lf 10045576 15970796) (.lf 12363786 19665443))) (.lf 17000222 27054791))) (.spC (.spT (.spC (.spT (.lf 10035768 15929966) (.lf 12351715 19621006)) (.spT (.lf 10016205 15870948) (.lf 12327637 19578871))) (.lf 16967071 26971867)) (.spT (.spC (.spT (.lf 9996657 15832515) (.lf 12303578 19533201)) (.spT (.lf 9982006 15795865) (.lf 12285546 19491127))) (.lf 16942229 26897341)))))) = true) ∧
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9920146 15757894) (.lf 12268394 19447997)) (.spT (.lf 9905586 15721295) (.lf 12250387 19405982))) (.lf 16918575 26825865)) (.spT (.spC (.spT (.lf 9843319 15634810) (.lf 12232474 19361892)) (.spT (.lf 9833678 15608508) (.lf 12220493 19331940))) (.lf 16885563 26743335))) (.spC (.spT (.spC (.spT (.lf 9814462 15569098) (.lf 12196613 19285254)) (.spT (.lf 9795199 15528515) (.lf 12172675 19237377))) (.lf 16869105 26677456)) (.spT (.spC (.spT (.lf 9785079 15499129) (.lf 12160099 19204159)) (.spT (.lf 9766061 15459060) (.lf 12136464 19156889))) (.lf 16836190 26595168)))) (.spC (.spC (.spT (.spC (.spT (.lf 9751792 15421572) (.lf 12118732 19113999)) (.spT (.lf 9742297 15342475) (.lf 12106932 19078598))) (.lf 16811592 26529610)) (.spT (.spC (.spT (.lf 9728033 15316782) (.lf 12089206 19047435)) (.spT (.lf 9713810 15280996) (.lf 12071531 19006195))) (.lf 16786977 26463972))) (.spC (.spT (.spC (.spT (.lf 9699579 15245762) (.lf 12053846 18965504)) (.spT (.lf 9685371 15215897) (.lf 12036189 18930190))) (.lf 16770568 26398333)) (.spT (.spC (.spT (.lf 9628955 15180329) (.lf 12024452 18891000)) (.spT (.lf 9657009 15152322) (.lf 12000944 18855738))) (.lf 16746025 26324706))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9596162 15068723) (.lf 11983500 18813567)) (.spT (.lf 9586763 15037180) (.lf 11971763 18778356))) (.lf 16721685 26259943)) (.spT (.spC (.spT (.lf 9577406 15004769) (.lf 11960078 18742293)) (.spT (.lf 9558627 14988646) (.lf 11936627 18718842))) (.lf 16705363 26194655))) (.spC (.spT (.spC (.spT (.lf 9544641 14939875) (.lf 11919161 18664613)) (.spT (.lf 9544641 14916458) (.lf 11919161 18641196))) (.lf 16680921 26129488)) (.spT (.spC (.spT (.lf 9525958 14885768) (.lf 11895830 18603215)) (.spT (.lf 9460848 14811611) (.lf 11872436 18568124))) (.lf 16664639 26072501)))) (.spC (.spC (.spT (.spC (.spT (.lf 9460925 14785361) (.lf 11872533 18541904)) (.spT (.lf 9442301 14746013) (.lf 11849162 18495162))) (.lf 16648372 26015585)) (.spT (.spC (.spT (.lf 9432721 14729564) (.lf 11837140 18474909)) (.spT (.lf 9423625 14698931) (.lf 11825725 18440665))) (.lf 16623997 25950584))) (.spC (.spT (.spC (.spT (.lf 9405337 14668104) (.lf 11802776 18402576)) (.spT (.lf 9396250 14591441) (.lf 11791372 18368365))) (.lf 16607767 25893759)) (.spT (.spC (.spT (.lf 9387078 14568521) (.lf 11779863 18341759)) (.spT (.lf 9368921 14541642) (.lf 11757078 18307581))) (.lf 16591556 25837022)))))) = true) ∧
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35727430 60971823) (.lf 35727430 60971823)) (.spC (.lf 35588142 60275382) (.lf 35588142 60275382))) (.spC (.spC (.lf 35449565 59616879) (.lf 35449565 59616879)) (.spC (.lf 35380395 59063520) (.lf 35380395 59063520)))) (.spC (.spC (.spC (.lf 35312334 58586280) (.lf 35312334 58586280)) (.spC (.lf 35277883 58138416) (.lf 35277883 58138416))) (.spC (.spC (.lf 35277883 57793905) (.lf 35277883 57793905)) (.spC (.lf 35277883 57449395) (.lf 35277883 57449395))))) (.spC (.spC (.spC (.spC (.lf 35294285 57176942) (.lf 35294285 57176942)) (.spC (.lf 35346011 56918313) (.lf 35346011 56918313))) (.spC (.spC (.lf 35397889 56710886) (.lf 35397889 56710886)) (.spC (.lf 35449767 56520668) (.lf 35449767 56520668)))) (.spC (.spC (.spC (.lf 35535808 56347571) (.lf 35535808 56347571)) (.spC (.lf 35622692 56208556) (.lf 35622692 56208556))) (.spC (.spC (.lf 35727294 56103920) (.lf 35727294 56103920)) (.spC (.lf 35814604 55981686) (.lf 35814604 55981686)))))) = true) :=
  ⟨c4_B8_sub_37, c4_B8_sub_38, c4_B8_sub_39⟩

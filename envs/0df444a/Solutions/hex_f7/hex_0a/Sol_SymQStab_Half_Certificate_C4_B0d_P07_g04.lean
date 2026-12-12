-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P07_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:36:37.057536+00:00
-- url     : https://prove2.me/submissions/21266506-5521-40e6-a38c-68e68c657815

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

private theorem c4_B0d_sub_134_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15404382 15404382) (.lf 16407627 16910304)) (.spT (.lf 15393235 15393235) (.lf 16399619 16902297))) (.lf 21761484 21761484)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15382119 15382119) (.lf 16383666 16886503)) (.spT (.lf 15371033 15371033) (.lf 16375674 16878511))) (.lf 21741497 21741497)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26851627 26851627) (.lf 28909213 29820484)) (.spT (.lf 26833438 26833438) (.lf 28880954 29792224))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 15359978 15359978) (.lf 16367651 16861697)) (.spT (.lf 15348953 15348953) (.lf 16359663 16853709))) (.spT (.lf 15332472 15332472) (.lf 16343718 16837780))) (.lf 21711772 21711772)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.lf 26806428 26806428) (.lf 28895104 29822698)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15310602 15310602) (.lf 16319824 16811850)) (.spT (.lf 15288852 15288852) (.lf 16303894 16795921))) (.lf 21672607 21672607)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15267221 15267221) (.lf 16280031 16772217)) (.spT (.lf 15245706 15245706) (.lf 16264132 16748369))) (.lf 21633972 21633972)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26770923 26770923) (.lf 28838779 29737846)) (.spT (.lf 26735990 26735990) (.lf 28810616 29709683))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p8 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15224309 15224309) (.lf 16248249 16730660)) (.spT (.lf 15203027 15203027) (.lf 16216514 16698925))) (.lf 21595859 21595859)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p9 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15181861 15181861) (.lf 16200678 16689950)) (.spT (.lf 15160809 15160809) (.lf 16184842 16658277))) (.lf 21558261 21558261)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p10 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26701623 26701623) (.lf 28768412 29669418)) (.spT (.lf 26667813 26667813) (.lf 28754372 29641338))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p11 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15139870 15139870) (.lf 16159217 16646670)) (.spT (.lf 15119044 15119044) (.lf 16143482 16623069))) (.lf 21521170 21521170)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p12 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15098330 15098330) (.lf 16127625 16606099)) (.spT (.lf 15077727 15077727) (.lf 16096218 16574692))) (.lf 21484581 21484581)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_134_p13 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26634552 26634552) (.lf 28712292 29601225)) (.spT (.lf 26601834 26601834) (.lf 28684294 29573227))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_134 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15404382 15404382) (.lf 16407627 16910304)) (.spT (.lf 15393235 15393235) (.lf 16399619 16902297))) (.lf 21761484 21761484)) (.spT (.spC (.spT (.lf 15382119 15382119) (.lf 16383666 16886503)) (.spT (.lf 15371033 15371033) (.lf 16375674 16878511))) (.lf 21741497 21741497))) (.spC (.spT (.lf 26851627 26851627) (.lf 28909213 29820484)) (.spT (.lf 26833438 26833438) (.lf 28880954 29792224)))) (.spT (.spT (.spC (.spC (.spT (.lf 15359978 15359978) (.lf 16367651 16861697)) (.spT (.lf 15348953 15348953) (.lf 16359663 16853709))) (.spT (.lf 15332472 15332472) (.lf 16343718 16837780))) (.lf 21711772 21711772)) (.spT (.lf 26806428 26806428) (.lf 28895104 29822698)))) (.spT (.spC (.spT (.spC (.spT (.lf 15310602 15310602) (.lf 16319824 16811850)) (.spT (.lf 15288852 15288852) (.lf 16303894 16795921))) (.lf 21672607 21672607)) (.spT (.spC (.spT (.lf 15267221 15267221) (.lf 16280031 16772217)) (.spT (.lf 15245706 15245706) (.lf 16264132 16748369))) (.lf 21633972 21633972))) (.spC (.spT (.lf 26770923 26770923) (.lf 28838779 29737846)) (.spT (.lf 26735990 26735990) (.lf 28810616 29709683))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15224309 15224309) (.lf 16248249 16730660)) (.spT (.lf 15203027 15203027) (.lf 16216514 16698925))) (.lf 21595859 21595859)) (.spT (.spC (.spT (.lf 15181861 15181861) (.lf 16200678 16689950)) (.spT (.lf 15160809 15160809) (.lf 16184842 16658277))) (.lf 21558261 21558261))) (.spC (.spT (.lf 26701623 26701623) (.lf 28768412 29669418)) (.spT (.lf 26667813 26667813) (.lf 28754372 29641338)))) (.spT (.spC (.spT (.spC (.spT (.lf 15139870 15139870) (.lf 16159217 16646670)) (.spT (.lf 15119044 15119044) (.lf 16143482 16623069))) (.lf 21521170 21521170)) (.spT (.spC (.spT (.lf 15098330 15098330) (.lf 16127625 16606099)) (.spT (.lf 15077727 15077727) (.lf 16096218 16574692))) (.lf 21484581 21484581))) (.spC (.spT (.lf 26634552 26634552) (.lf 28712292 29601225)) (.spT (.lf 26601834 26601834) (.lf 28684294 29573227)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩) (by decide +kernel) c4_B0d_sub_134_p0 c4_B0d_sub_134_p1) c4_B0d_sub_134_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_134_p3 c4_B0d_sub_134_p4)) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩) (by decide +kernel) c4_B0d_sub_134_p5 c4_B0d_sub_134_p6) c4_B0d_sub_134_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩) (by decide +kernel) c4_B0d_sub_134_p8 c4_B0d_sub_134_p9) c4_B0d_sub_134_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩) (by decide +kernel) c4_B0d_sub_134_p11 c4_B0d_sub_134_p12) c4_B0d_sub_134_p13)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15404382 15404382) (.lf 16407627 16910304)) (.spT (.lf 15393235 15393235) (.lf 16399619 16902297))) (.lf 21761484 21761484)) (.spT (.spC (.spT (.lf 15382119 15382119) (.lf 16383666 16886503)) (.spT (.lf 15371033 15371033) (.lf 16375674 16878511))) (.lf 21741497 21741497))) (.spC (.spT (.lf 26851627 26851627) (.lf 28909213 29820484)) (.spT (.lf 26833438 26833438) (.lf 28880954 29792224)))) (.spT (.spT (.spC (.spC (.spT (.lf 15359978 15359978) (.lf 16367651 16861697)) (.spT (.lf 15348953 15348953) (.lf 16359663 16853709))) (.spT (.lf 15332472 15332472) (.lf 16343718 16837780))) (.lf 21711772 21711772)) (.spT (.lf 26806428 26806428) (.lf 28895104 29822698)))) (.spT (.spC (.spT (.spC (.spT (.lf 15310602 15310602) (.lf 16319824 16811850)) (.spT (.lf 15288852 15288852) (.lf 16303894 16795921))) (.lf 21672607 21672607)) (.spT (.spC (.spT (.lf 15267221 15267221) (.lf 16280031 16772217)) (.spT (.lf 15245706 15245706) (.lf 16264132 16748369))) (.lf 21633972 21633972))) (.spC (.spT (.lf 26770923 26770923) (.lf 28838779 29737846)) (.spT (.lf 26735990 26735990) (.lf 28810616 29709683))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15224309 15224309) (.lf 16248249 16730660)) (.spT (.lf 15203027 15203027) (.lf 16216514 16698925))) (.lf 21595859 21595859)) (.spT (.spC (.spT (.lf 15181861 15181861) (.lf 16200678 16689950)) (.spT (.lf 15160809 15160809) (.lf 16184842 16658277))) (.lf 21558261 21558261))) (.spC (.spT (.lf 26701623 26701623) (.lf 28768412 29669418)) (.spT (.lf 26667813 26667813) (.lf 28754372 29641338)))) (.spT (.spC (.spT (.spC (.spT (.lf 15139870 15139870) (.lf 16159217 16646670)) (.spT (.lf 15119044 15119044) (.lf 16143482 16623069))) (.lf 21521170 21521170)) (.spT (.spC (.spT (.lf 15098330 15098330) (.lf 16127625 16606099)) (.spT (.lf 15077727 15077727) (.lf 16096218 16574692))) (.lf 21484581 21484581))) (.spC (.spT (.lf 26634552 26634552) (.lf 28712292 29601225)) (.spT (.lf 26601834 26601834) (.lf 28684294 29573227)))))) = true) :=
  c4_B0d_sub_134

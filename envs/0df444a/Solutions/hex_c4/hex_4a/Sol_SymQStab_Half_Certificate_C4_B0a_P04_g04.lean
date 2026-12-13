-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P04_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:06.419217+00:00
-- url     : https://prove2.me/submissions/a0c6c871-af7f-48cb-bfeb-b499524591fe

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

private theorem c4_B0a_sub_78_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212240991403777201261122682880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9113312 9113312) (.lf 9767683 9814615)) (.spT (.lf 9106377 9106377) (.lf 9762911 9809843))) (.lf 12503727 12503727)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212240991403777201261122682880, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9099457 9099457) (.lf 9756825 9803758)) (.spT (.lf 9092550 9092550) (.lf 9747302 9794235))) (.lf 12491386 12491386)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15218835 15218835) (.lf 16532526 16620597)) (.spT (.lf 15207694 15207694) (.lf 16524462 16612533))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212260334216891035327917981696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9085658 9085658) (.lf 9742533 9789498)) (.spT (.lf 9078780 9078780) (.lf 9733023 9779989))) (.lf 12479101 12479101)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212260334216891035327917981696, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9071916 9071916) (.lf 9728259 9775231)) (.spT (.lf 9065066 9065066) (.lf 9723509 9770481))) (.lf 12466870 12466870)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15196607 15196607) (.lf 16516362 16599141)) (.spT (.lf 15185575 15185575) (.lf 16500256 16583036))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22002527 22002527) (.lf 27433942 27433942)) (.spT (.lf 21986349 21986349) (.lf 27422560 27422560))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212279677030004869394713280512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9058229 9058229) (.lf 9718055 9762941)) (.spT (.lf 9051407 9051407) (.lf 9708569 9753455))) (.lf 12454694 12454694)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212279677030004869394713280512, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9044598 9044598) (.lf 9702519 9747423)) (.spT (.lf 9037804 9037804) (.lf 9697784 9742688))) (.lf 12442572 12442572)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15174596 15174596) (.lf 16490750 16578864)) (.spT (.lf 15163670 15163670) (.lf 16482709 16570824))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212299019843118703461508579328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9031023 9031023) (.lf 9688369 9733304)) (.spT (.lf 9024256 9024256) (.lf 9683640 9728576))) (.lf 12430505 12430505)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212299019843118703461508579328, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9017502 9017502) (.lf 9674207 9719148)) (.spT (.lf 9010763 9010763) (.lf 9669483 9714424))) (.lf 12418491 12418491)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15152798 15152798) (.lf 16466699 16554782)) (.spT (.lf 15141979 15141979) (.lf 16458670 16546753))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_78_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21970377 21970377) (.lf 27411377 27411377)) (.spT (.lf 21954609 21954609) (.lf 27400390 27400390))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_78 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9113312 9113312) (.lf 9767683 9814615)) (.spT (.lf 9106377 9106377) (.lf 9762911 9809843))) (.lf 12503727 12503727)) (.spT (.spC (.spT (.lf 9099457 9099457) (.lf 9756825 9803758)) (.spT (.lf 9092550 9092550) (.lf 9747302 9794235))) (.lf 12491386 12491386))) (.spC (.spT (.lf 15218835 15218835) (.lf 16532526 16620597)) (.spT (.lf 15207694 15207694) (.lf 16524462 16612533)))) (.spT (.spC (.spT (.spC (.spT (.lf 9085658 9085658) (.lf 9742533 9789498)) (.spT (.lf 9078780 9078780) (.lf 9733023 9779989))) (.lf 12479101 12479101)) (.spT (.spC (.spT (.lf 9071916 9071916) (.lf 9728259 9775231)) (.spT (.lf 9065066 9065066) (.lf 9723509 9770481))) (.lf 12466870 12466870))) (.spC (.spT (.lf 15196607 15196607) (.lf 16516362 16599141)) (.spT (.lf 15185575 15185575) (.lf 16500256 16583036))))) (.spC (.spT (.lf 22002527 22002527) (.lf 27433942 27433942)) (.spT (.lf 21986349 21986349) (.lf 27422560 27422560)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9058229 9058229) (.lf 9718055 9762941)) (.spT (.lf 9051407 9051407) (.lf 9708569 9753455))) (.lf 12454694 12454694)) (.spT (.spC (.spT (.lf 9044598 9044598) (.lf 9702519 9747423)) (.spT (.lf 9037804 9037804) (.lf 9697784 9742688))) (.lf 12442572 12442572))) (.spC (.spT (.lf 15174596 15174596) (.lf 16490750 16578864)) (.spT (.lf 15163670 15163670) (.lf 16482709 16570824)))) (.spT (.spC (.spT (.spC (.spT (.lf 9031023 9031023) (.lf 9688369 9733304)) (.spT (.lf 9024256 9024256) (.lf 9683640 9728576))) (.lf 12430505 12430505)) (.spT (.spC (.spT (.lf 9017502 9017502) (.lf 9674207 9719148)) (.spT (.lf 9010763 9010763) (.lf 9669483 9714424))) (.lf 12418491 12418491))) (.spC (.spT (.lf 15152798 15152798) (.lf 16466699 16554782)) (.spT (.lf 15141979 15141979) (.lf 16458670 16546753))))) (.spC (.spT (.lf 21970377 21970377) (.lf 27411377 27411377)) (.spT (.lf 21954609 21954609) (.lf 27400390 27400390))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212240991403777201261122682880, 0, true⟩) (by decide +kernel) c4_B0a_sub_78_p0 c4_B0a_sub_78_p1) c4_B0a_sub_78_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212260334216891035327917981696, 0, true⟩) (by decide +kernel) c4_B0a_sub_78_p3 c4_B0a_sub_78_p4) c4_B0a_sub_78_p5)) c4_B0a_sub_78_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212279677030004869394713280512, 0, true⟩) (by decide +kernel) c4_B0a_sub_78_p7 c4_B0a_sub_78_p8) c4_B0a_sub_78_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212299019843118703461508579328, 0, true⟩) (by decide +kernel) c4_B0a_sub_78_p10 c4_B0a_sub_78_p11) c4_B0a_sub_78_p12)) c4_B0a_sub_78_p13))

private theorem c4_B0a_sub_79_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212318362656232537528303878144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9004037 9004037) (.lf 9660114 9705810)) (.spT (.lf 8997324 8997324) (.lf 9655395 9701091))) (.lf 12406530 12406530)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212318362656232537528303878144, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8990625 8990625) (.lf 9650710 9696415)) (.spT (.lf 8983939 8983939) (.lf 9641286 9686991))) (.lf 12394623 12394623)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15131211 15131211) (.lf 16448230 16529482)) (.spT (.lf 15120496 15120496) (.lf 16440191 16521443))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212337705469346371595099176960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8977267 8977267) (.lf 9635281 9680360)) (.spT (.lf 8970609 8970609) (.lf 9630579 9675658))) (.lf 12382768 12382768)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212337705469346371595099176960, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8963963 8963963) (.lf 9621188 9666272)) (.spT (.lf 8957331 8957331) (.lf 9616490 9661574))) (.lf 12370966 12370966)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15109833 15109833) (.lf 16432234 16514817)) (.spT (.lf 15099222 15099222) (.lf 16424206 16506790))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21939041 21939041) (.lf 27389597 27389597)) (.spT (.lf 21923673 21923673) (.lf 27378994 27378994))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212357048282460205661894475776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8950713 8950713) (.lf 9611794 9656967)) (.spT (.lf 8944107 8944107) (.lf 9602412 9647585))) (.lf 12359215 12359215)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212357048282460205661894475776, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8937515 8937515) (.lf 9597065 9642242)) (.spT (.lf 8930936 8930936) (.lf 9592381 9637558))) (.lf 12347517 12347517)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15088661 15088661) (.lf 16408187 16493476)) (.spT (.lf 15078151 15078151) (.lf 16400175 16485464))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212376391095574039728689774592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8924370 8924370) (.lf 9583013 9629588)) (.spT (.lf 8917817 8917817) (.lf 9578334 9624909))) (.lf 12335870 12335870)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212376391095574039728689774592, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8911277 8911277) (.lf 9568989 9615572)) (.spT (.lf 8904751 8904751) (.lf 9564317 9610900))) (.lf 12324274 12324274)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15067692 15067692) (.lf 16392163 16476094)) (.spT (.lf 15057283 15057283) (.lf 16384167 16468097))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_79_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21908500 21908500) (.lf 27368580 27368580)) (.spT (.lf 21893521 21893521) (.lf 27358353 27358353))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_79 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9004037 9004037) (.lf 9660114 9705810)) (.spT (.lf 8997324 8997324) (.lf 9655395 9701091))) (.lf 12406530 12406530)) (.spT (.spC (.spT (.lf 8990625 8990625) (.lf 9650710 9696415)) (.spT (.lf 8983939 8983939) (.lf 9641286 9686991))) (.lf 12394623 12394623))) (.spC (.spT (.lf 15131211 15131211) (.lf 16448230 16529482)) (.spT (.lf 15120496 15120496) (.lf 16440191 16521443)))) (.spT (.spC (.spT (.spC (.spT (.lf 8977267 8977267) (.lf 9635281 9680360)) (.spT (.lf 8970609 8970609) (.lf 9630579 9675658))) (.lf 12382768 12382768)) (.spT (.spC (.spT (.lf 8963963 8963963) (.lf 9621188 9666272)) (.spT (.lf 8957331 8957331) (.lf 9616490 9661574))) (.lf 12370966 12370966))) (.spC (.spT (.lf 15109833 15109833) (.lf 16432234 16514817)) (.spT (.lf 15099222 15099222) (.lf 16424206 16506790))))) (.spC (.spT (.lf 21939041 21939041) (.lf 27389597 27389597)) (.spT (.lf 21923673 21923673) (.lf 27378994 27378994)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8950713 8950713) (.lf 9611794 9656967)) (.spT (.lf 8944107 8944107) (.lf 9602412 9647585))) (.lf 12359215 12359215)) (.spT (.spC (.spT (.lf 8937515 8937515) (.lf 9597065 9642242)) (.spT (.lf 8930936 8930936) (.lf 9592381 9637558))) (.lf 12347517 12347517))) (.spC (.spT (.lf 15088661 15088661) (.lf 16408187 16493476)) (.spT (.lf 15078151 15078151) (.lf 16400175 16485464)))) (.spT (.spC (.spT (.spC (.spT (.lf 8924370 8924370) (.lf 9583013 9629588)) (.spT (.lf 8917817 8917817) (.lf 9578334 9624909))) (.lf 12335870 12335870)) (.spT (.spC (.spT (.lf 8911277 8911277) (.lf 9568989 9615572)) (.spT (.lf 8904751 8904751) (.lf 9564317 9610900))) (.lf 12324274 12324274))) (.spC (.spT (.lf 15067692 15067692) (.lf 16392163 16476094)) (.spT (.lf 15057283 15057283) (.lf 16384167 16468097))))) (.spC (.spT (.lf 21908500 21908500) (.lf 27368580 27368580)) (.spT (.lf 21893521 21893521) (.lf 27358353 27358353))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212318362656232537528303878144, 0, true⟩) (by decide +kernel) c4_B0a_sub_79_p0 c4_B0a_sub_79_p1) c4_B0a_sub_79_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212337705469346371595099176960, 0, true⟩) (by decide +kernel) c4_B0a_sub_79_p3 c4_B0a_sub_79_p4) c4_B0a_sub_79_p5)) c4_B0a_sub_79_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212357048282460205661894475776, 0, true⟩) (by decide +kernel) c4_B0a_sub_79_p7 c4_B0a_sub_79_p8) c4_B0a_sub_79_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212376391095574039728689774592, 0, true⟩) (by decide +kernel) c4_B0a_sub_79_p10 c4_B0a_sub_79_p11) c4_B0a_sub_79_p12)) c4_B0a_sub_79_p13))

private theorem c4_B0a_sub_80_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212395733908687873795485073408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8898237 8898237) (.lf 9558987 9604321)) (.spT (.lf 8891736 8891736) (.lf 9554322 9599656))) (.lf 12312729 12312729)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212395733908687873795485073408, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8885248 8885248) (.lf 9544987 9590326)) (.spT (.lf 8878773 8878773) (.lf 9540326 9585666))) (.lf 12301234 12301234)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15046924 15046924) (.lf 16368182 16456162)) (.spT (.lf 15036615 15036615) (.lf 16360194 16448173))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212415076721801707862280372224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8872311 8872311) (.lf 9534993 9577053)) (.spT (.lf 8865861 8865861) (.lf 9525686 9572400))) (.lf 12289790 12289790)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212415076721801707862280372224, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8859424 8859424) (.lf 9521019 9563094)) (.spT (.lf 8853000 8853000) (.lf 9516373 9558447))) (.lf 12278396 12278396)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15026355 15026355) (.lf 16344186 16433435)) (.spT (.lf 15016144 15016144) (.lf 16344186 16425462))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21878734 21878734) (.lf 27348310 27348310)) (.spT (.lf 21864135 21864135) (.lf 27338448 27338448))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212434419534915541929075671040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8846589 8846589) (.lf 9510633 9556299)) (.spT (.lf 8840190 8840190) (.lf 9501350 9547016))) (.lf 12267051 12267051)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212434419534915541929075671040, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8833804 8833804) (.lf 9496045 9541048)) (.spT (.lf 8827430 8827430) (.lf 9491410 9536414))) (.lf 12255756 12255756)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15005982 15005982) (.lf 16334301 16422462)) (.spT (.lf 14995868 14995868) (.lf 16318373 16406534))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212453762348029375995870969856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8821069 8821069) (.lf 9482209 9527249)) (.spT (.lf 8814721 8814721) (.lf 9477579 9522619))) (.lf 12244510 12244510)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212453762348029375995870969856, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8808385 8808385) (.lf 9472954 9518000)) (.spT (.lf 8802061 8802061) (.lf 9463703 9508749))) (.lf 12233312 12233312)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14985802 14985802) (.lf 16313166 16398606)) (.spT (.lf 14975785 14975785) (.lf 16305205 16390645))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_80_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21849723 21849723) (.lf 27328766 27328766)) (.spT (.lf 21835495 21835495) (.lf 27319261 27319261))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_80 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8898237 8898237) (.lf 9558987 9604321)) (.spT (.lf 8891736 8891736) (.lf 9554322 9599656))) (.lf 12312729 12312729)) (.spT (.spC (.spT (.lf 8885248 8885248) (.lf 9544987 9590326)) (.spT (.lf 8878773 8878773) (.lf 9540326 9585666))) (.lf 12301234 12301234))) (.spC (.spT (.lf 15046924 15046924) (.lf 16368182 16456162)) (.spT (.lf 15036615 15036615) (.lf 16360194 16448173)))) (.spT (.spC (.spT (.spC (.spT (.lf 8872311 8872311) (.lf 9534993 9577053)) (.spT (.lf 8865861 8865861) (.lf 9525686 9572400))) (.lf 12289790 12289790)) (.spT (.spC (.spT (.lf 8859424 8859424) (.lf 9521019 9563094)) (.spT (.lf 8853000 8853000) (.lf 9516373 9558447))) (.lf 12278396 12278396))) (.spC (.spT (.lf 15026355 15026355) (.lf 16344186 16433435)) (.spT (.lf 15016144 15016144) (.lf 16344186 16425462))))) (.spC (.spT (.lf 21878734 21878734) (.lf 27348310 27348310)) (.spT (.lf 21864135 21864135) (.lf 27338448 27338448)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8846589 8846589) (.lf 9510633 9556299)) (.spT (.lf 8840190 8840190) (.lf 9501350 9547016))) (.lf 12267051 12267051)) (.spT (.spC (.spT (.lf 8833804 8833804) (.lf 9496045 9541048)) (.spT (.lf 8827430 8827430) (.lf 9491410 9536414))) (.lf 12255756 12255756))) (.spC (.spT (.lf 15005982 15005982) (.lf 16334301 16422462)) (.spT (.lf 14995868 14995868) (.lf 16318373 16406534)))) (.spT (.spC (.spT (.spC (.spT (.lf 8821069 8821069) (.lf 9482209 9527249)) (.spT (.lf 8814721 8814721) (.lf 9477579 9522619))) (.lf 12244510 12244510)) (.spT (.spC (.spT (.lf 8808385 8808385) (.lf 9472954 9518000)) (.spT (.lf 8802061 8802061) (.lf 9463703 9508749))) (.lf 12233312 12233312))) (.spC (.spT (.lf 14985802 14985802) (.lf 16313166 16398606)) (.spT (.lf 14975785 14975785) (.lf 16305205 16390645))))) (.spC (.spT (.lf 21849723 21849723) (.lf 27328766 27328766)) (.spT (.lf 21835495 21835495) (.lf 27319261 27319261))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212395733908687873795485073408, 0, true⟩) (by decide +kernel) c4_B0a_sub_80_p0 c4_B0a_sub_80_p1) c4_B0a_sub_80_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212415076721801707862280372224, 0, true⟩) (by decide +kernel) c4_B0a_sub_80_p3 c4_B0a_sub_80_p4) c4_B0a_sub_80_p5)) c4_B0a_sub_80_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212434419534915541929075671040, 0, true⟩) (by decide +kernel) c4_B0a_sub_80_p7 c4_B0a_sub_80_p8) c4_B0a_sub_80_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212453762348029375995870969856, 0, true⟩) (by decide +kernel) c4_B0a_sub_80_p10 c4_B0a_sub_80_p11) c4_B0a_sub_80_p12)) c4_B0a_sub_80_p13))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9113312 9113312) (.lf 9767683 9814615)) (.spT (.lf 9106377 9106377) (.lf 9762911 9809843))) (.lf 12503727 12503727)) (.spT (.spC (.spT (.lf 9099457 9099457) (.lf 9756825 9803758)) (.spT (.lf 9092550 9092550) (.lf 9747302 9794235))) (.lf 12491386 12491386))) (.spC (.spT (.lf 15218835 15218835) (.lf 16532526 16620597)) (.spT (.lf 15207694 15207694) (.lf 16524462 16612533)))) (.spT (.spC (.spT (.spC (.spT (.lf 9085658 9085658) (.lf 9742533 9789498)) (.spT (.lf 9078780 9078780) (.lf 9733023 9779989))) (.lf 12479101 12479101)) (.spT (.spC (.spT (.lf 9071916 9071916) (.lf 9728259 9775231)) (.spT (.lf 9065066 9065066) (.lf 9723509 9770481))) (.lf 12466870 12466870))) (.spC (.spT (.lf 15196607 15196607) (.lf 16516362 16599141)) (.spT (.lf 15185575 15185575) (.lf 16500256 16583036))))) (.spC (.spT (.lf 22002527 22002527) (.lf 27433942 27433942)) (.spT (.lf 21986349 21986349) (.lf 27422560 27422560)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9058229 9058229) (.lf 9718055 9762941)) (.spT (.lf 9051407 9051407) (.lf 9708569 9753455))) (.lf 12454694 12454694)) (.spT (.spC (.spT (.lf 9044598 9044598) (.lf 9702519 9747423)) (.spT (.lf 9037804 9037804) (.lf 9697784 9742688))) (.lf 12442572 12442572))) (.spC (.spT (.lf 15174596 15174596) (.lf 16490750 16578864)) (.spT (.lf 15163670 15163670) (.lf 16482709 16570824)))) (.spT (.spC (.spT (.spC (.spT (.lf 9031023 9031023) (.lf 9688369 9733304)) (.spT (.lf 9024256 9024256) (.lf 9683640 9728576))) (.lf 12430505 12430505)) (.spT (.spC (.spT (.lf 9017502 9017502) (.lf 9674207 9719148)) (.spT (.lf 9010763 9010763) (.lf 9669483 9714424))) (.lf 12418491 12418491))) (.spC (.spT (.lf 15152798 15152798) (.lf 16466699 16554782)) (.spT (.lf 15141979 15141979) (.lf 16458670 16546753))))) (.spC (.spT (.lf 21970377 21970377) (.lf 27411377 27411377)) (.spT (.lf 21954609 21954609) (.lf 27400390 27400390))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9004037 9004037) (.lf 9660114 9705810)) (.spT (.lf 8997324 8997324) (.lf 9655395 9701091))) (.lf 12406530 12406530)) (.spT (.spC (.spT (.lf 8990625 8990625) (.lf 9650710 9696415)) (.spT (.lf 8983939 8983939) (.lf 9641286 9686991))) (.lf 12394623 12394623))) (.spC (.spT (.lf 15131211 15131211) (.lf 16448230 16529482)) (.spT (.lf 15120496 15120496) (.lf 16440191 16521443)))) (.spT (.spC (.spT (.spC (.spT (.lf 8977267 8977267) (.lf 9635281 9680360)) (.spT (.lf 8970609 8970609) (.lf 9630579 9675658))) (.lf 12382768 12382768)) (.spT (.spC (.spT (.lf 8963963 8963963) (.lf 9621188 9666272)) (.spT (.lf 8957331 8957331) (.lf 9616490 9661574))) (.lf 12370966 12370966))) (.spC (.spT (.lf 15109833 15109833) (.lf 16432234 16514817)) (.spT (.lf 15099222 15099222) (.lf 16424206 16506790))))) (.spC (.spT (.lf 21939041 21939041) (.lf 27389597 27389597)) (.spT (.lf 21923673 21923673) (.lf 27378994 27378994)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8950713 8950713) (.lf 9611794 9656967)) (.spT (.lf 8944107 8944107) (.lf 9602412 9647585))) (.lf 12359215 12359215)) (.spT (.spC (.spT (.lf 8937515 8937515) (.lf 9597065 9642242)) (.spT (.lf 8930936 8930936) (.lf 9592381 9637558))) (.lf 12347517 12347517))) (.spC (.spT (.lf 15088661 15088661) (.lf 16408187 16493476)) (.spT (.lf 15078151 15078151) (.lf 16400175 16485464)))) (.spT (.spC (.spT (.spC (.spT (.lf 8924370 8924370) (.lf 9583013 9629588)) (.spT (.lf 8917817 8917817) (.lf 9578334 9624909))) (.lf 12335870 12335870)) (.spT (.spC (.spT (.lf 8911277 8911277) (.lf 9568989 9615572)) (.spT (.lf 8904751 8904751) (.lf 9564317 9610900))) (.lf 12324274 12324274))) (.spC (.spT (.lf 15067692 15067692) (.lf 16392163 16476094)) (.spT (.lf 15057283 15057283) (.lf 16384167 16468097))))) (.spC (.spT (.lf 21908500 21908500) (.lf 27368580 27368580)) (.spT (.lf 21893521 21893521) (.lf 27358353 27358353))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8898237 8898237) (.lf 9558987 9604321)) (.spT (.lf 8891736 8891736) (.lf 9554322 9599656))) (.lf 12312729 12312729)) (.spT (.spC (.spT (.lf 8885248 8885248) (.lf 9544987 9590326)) (.spT (.lf 8878773 8878773) (.lf 9540326 9585666))) (.lf 12301234 12301234))) (.spC (.spT (.lf 15046924 15046924) (.lf 16368182 16456162)) (.spT (.lf 15036615 15036615) (.lf 16360194 16448173)))) (.spT (.spC (.spT (.spC (.spT (.lf 8872311 8872311) (.lf 9534993 9577053)) (.spT (.lf 8865861 8865861) (.lf 9525686 9572400))) (.lf 12289790 12289790)) (.spT (.spC (.spT (.lf 8859424 8859424) (.lf 9521019 9563094)) (.spT (.lf 8853000 8853000) (.lf 9516373 9558447))) (.lf 12278396 12278396))) (.spC (.spT (.lf 15026355 15026355) (.lf 16344186 16433435)) (.spT (.lf 15016144 15016144) (.lf 16344186 16425462))))) (.spC (.spT (.lf 21878734 21878734) (.lf 27348310 27348310)) (.spT (.lf 21864135 21864135) (.lf 27338448 27338448)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8846589 8846589) (.lf 9510633 9556299)) (.spT (.lf 8840190 8840190) (.lf 9501350 9547016))) (.lf 12267051 12267051)) (.spT (.spC (.spT (.lf 8833804 8833804) (.lf 9496045 9541048)) (.spT (.lf 8827430 8827430) (.lf 9491410 9536414))) (.lf 12255756 12255756))) (.spC (.spT (.lf 15005982 15005982) (.lf 16334301 16422462)) (.spT (.lf 14995868 14995868) (.lf 16318373 16406534)))) (.spT (.spC (.spT (.spC (.spT (.lf 8821069 8821069) (.lf 9482209 9527249)) (.spT (.lf 8814721 8814721) (.lf 9477579 9522619))) (.lf 12244510 12244510)) (.spT (.spC (.spT (.lf 8808385 8808385) (.lf 9472954 9518000)) (.spT (.lf 8802061 8802061) (.lf 9463703 9508749))) (.lf 12233312 12233312))) (.spC (.spT (.lf 14985802 14985802) (.lf 16313166 16398606)) (.spT (.lf 14975785 14975785) (.lf 16305205 16390645))))) (.spC (.spT (.lf 21849723 21849723) (.lf 27328766 27328766)) (.spT (.lf 21835495 21835495) (.lf 27319261 27319261))))) = true) :=
  ⟨c4_B0a_sub_78, c4_B0a_sub_79, c4_B0a_sub_80⟩

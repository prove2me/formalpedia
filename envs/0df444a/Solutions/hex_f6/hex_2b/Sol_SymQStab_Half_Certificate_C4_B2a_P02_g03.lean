-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:56.718066+00:00
-- url     : https://prove2.me/submissions/47281e37-0c87-4bf5-adf6-14dcd44c97f6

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

private theorem c4_B2a_sub_52_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11424811 11424811) (.lf 12072644 13451371)) (.spT (.lf 11405241 11405241) (.lf 12049064 13427792))) (.lf 18273516 18273516)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11385766 11385766) (.lf 12035165 13404907)) (.spT (.lf 11366385 11366385) (.lf 12023354 13393096))) (.lf 18241246 18241246)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23760317 23760317) (.lf 24969328 27883015)) (.spT (.lf 23733391 23733391) (.lf 24945015 27858702))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11347099 11347099) (.lf 12005416 13363888)) (.spT (.lf 11327906 11327906) (.lf 11987881 13346353))) (.lf 18209340 18209340)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11308805 11308805) (.lf 11968894 13329896)) (.spT (.lf 11289796 11289796) (.lf 11951328 13306473))) (.lf 18177792 18177792)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23706819 23706819) (.lf 24928897 27836827)) (.spT (.lf 23680594 23680594) (.lf 24904481 27800203))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11270879 11270879) (.lf 11934754 13290034)) (.spT (.lf 11252052 11252052) (.lf 11917297 13266758))) (.lf 18146597 18146597)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11233315 11233315) (.lf 11899783 13245613)) (.spT (.lf 11214668 11214668) (.lf 11888174 13234003))) (.lf 18115751 18115751)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23654712 23654712) (.lf 24888526 27782389)) (.spT (.lf 23629167 23629167) (.lf 24876392 27758120))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11196109 11196109) (.lf 11871590 13208727)) (.spT (.lf 11177638 11177638) (.lf 11848426 13191354))) (.lf 18085247 18085247)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11159255 11159255) (.lf 11836889 13173364)) (.spT (.lf 11140958 11140958) (.lf 11813770 13150245))) (.lf 18055082 18055082)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_52_p11 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23603955 23603955) (.lf 24856118 27729271)) (.spT (.lf 23579071 23579071) (.lf 24843976 27704986))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_52 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11424811 11424811) (.lf 12072644 13451371)) (.spT (.lf 11405241 11405241) (.lf 12049064 13427792))) (.lf 18273516 18273516)) (.spT (.spC (.spT (.lf 11385766 11385766) (.lf 12035165 13404907)) (.spT (.lf 11366385 11366385) (.lf 12023354 13393096))) (.lf 18241246 18241246))) (.spC (.spT (.lf 23760317 23760317) (.lf 24969328 27883015)) (.spT (.lf 23733391 23733391) (.lf 24945015 27858702)))) (.spT (.spC (.spT (.spC (.spT (.lf 11347099 11347099) (.lf 12005416 13363888)) (.spT (.lf 11327906 11327906) (.lf 11987881 13346353))) (.lf 18209340 18209340)) (.spT (.spC (.spT (.lf 11308805 11308805) (.lf 11968894 13329896)) (.spT (.lf 11289796 11289796) (.lf 11951328 13306473))) (.lf 18177792 18177792))) (.spC (.spT (.lf 23706819 23706819) (.lf 24928897 27836827)) (.spT (.lf 23680594 23680594) (.lf 24904481 27800203))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11270879 11270879) (.lf 11934754 13290034)) (.spT (.lf 11252052 11252052) (.lf 11917297 13266758))) (.lf 18146597 18146597)) (.spT (.spC (.spT (.lf 11233315 11233315) (.lf 11899783 13245613)) (.spT (.lf 11214668 11214668) (.lf 11888174 13234003))) (.lf 18115751 18115751))) (.spC (.spT (.lf 23654712 23654712) (.lf 24888526 27782389)) (.spT (.lf 23629167 23629167) (.lf 24876392 27758120)))) (.spT (.spC (.spT (.spC (.spT (.lf 11196109 11196109) (.lf 11871590 13208727)) (.spT (.lf 11177638 11177638) (.lf 11848426 13191354))) (.lf 18085247 18085247)) (.spT (.spC (.spT (.lf 11159255 11159255) (.lf 11836889 13173364)) (.spT (.lf 11140958 11140958) (.lf 11813770 13150245))) (.lf 18055082 18055082))) (.spC (.spT (.lf 23603955 23603955) (.lf 24856118 27729271)) (.spT (.lf 23579071 23579071) (.lf 24843976 27704986)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩) (by decide +kernel) c4_B2a_sub_52_p0 c4_B2a_sub_52_p1) c4_B2a_sub_52_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩) (by decide +kernel) c4_B2a_sub_52_p3 c4_B2a_sub_52_p4) c4_B2a_sub_52_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩) (by decide +kernel) c4_B2a_sub_52_p6 c4_B2a_sub_52_p7) c4_B2a_sub_52_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩) (by decide +kernel) c4_B2a_sub_52_p9 c4_B2a_sub_52_p10) c4_B2a_sub_52_p11)))

private theorem c4_B2a_sub_53_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11122748 11122748) (.lf 11802026 13128439)) (.spT (.lf 11104624 11104624) (.lf 11790489 13116902))) (.lf 18025250 18025250)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11086584 11086584) (.lf 11768733 13098853)) (.spT (.lf 11068629 11068629) (.lf 11757274 13075934))) (.lf 17995747 17995747)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23554510 23554510) (.lf 24807141 27671687)) (.spT (.lf 23530268 23530268) (.lf 24795028 27647461))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11050757 11050757) (.lf 11745770 13059488)) (.spT (.lf 11032969 11032969) (.lf 11722896 13042332))) (.lf 17966567 17966567)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11015264 11015264) (.lf 11711392 13024398)) (.spT (.lf 10997640 10997640) (.lf 11699977 13007276))) (.lf 17937708 17937708)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23506339 23506339) (.lf 24770802 27633795)) (.spT (.lf 23482720 23482720) (.lf 24758719 27597545))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10980099 10980099) (.lf 11671482 12982939)) (.spT (.lf 10962638 10962638) (.lf 11665789 12965859))) (.lf 17909163 17909163)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10945257 10945257) (.lf 11648620 12952361)) (.spT (.lf 10927957 10927957) (.lf 11631573 12929632))) (.lf 17880929 17880929)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23459406 23459406) (.lf 24746636 27580830)) (.spT (.lf 23436393 23436393) (.lf 24722528 27556722))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10910736 10910736) (.lf 11614548 12914987)) (.spT (.lf 10893593 10893593) (.lf 11603206 12897974))) (.lf 17853001 17853001)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10876529 10876529) (.lf 11586092 12876927)) (.spT (.lf 10859543 10859543) (.lf 11569112 12859947))) (.lf 17825375 17825375)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_53_p11 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23413677 23413677) (.lf 24710380 27536355)) (.spT (.lf 23391253 23391253) (.lf 24698349 27512294))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_53 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11122748 11122748) (.lf 11802026 13128439)) (.spT (.lf 11104624 11104624) (.lf 11790489 13116902))) (.lf 18025250 18025250)) (.spT (.spC (.spT (.lf 11086584 11086584) (.lf 11768733 13098853)) (.spT (.lf 11068629 11068629) (.lf 11757274 13075934))) (.lf 17995747 17995747))) (.spC (.spT (.lf 23554510 23554510) (.lf 24807141 27671687)) (.spT (.lf 23530268 23530268) (.lf 24795028 27647461)))) (.spT (.spC (.spT (.spC (.spT (.lf 11050757 11050757) (.lf 11745770 13059488)) (.spT (.lf 11032969 11032969) (.lf 11722896 13042332))) (.lf 17966567 17966567)) (.spT (.spC (.spT (.lf 11015264 11015264) (.lf 11711392 13024398)) (.spT (.lf 10997640 10997640) (.lf 11699977 13007276))) (.lf 17937708 17937708))) (.spC (.spT (.lf 23506339 23506339) (.lf 24770802 27633795)) (.spT (.lf 23482720 23482720) (.lf 24758719 27597545))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10980099 10980099) (.lf 11671482 12982939)) (.spT (.lf 10962638 10962638) (.lf 11665789 12965859))) (.lf 17909163 17909163)) (.spT (.spC (.spT (.lf 10945257 10945257) (.lf 11648620 12952361)) (.spT (.lf 10927957 10927957) (.lf 11631573 12929632))) (.lf 17880929 17880929))) (.spC (.spT (.lf 23459406 23459406) (.lf 24746636 27580830)) (.spT (.lf 23436393 23436393) (.lf 24722528 27556722)))) (.spT (.spC (.spT (.spC (.spT (.lf 10910736 10910736) (.lf 11614548 12914987)) (.spT (.lf 10893593 10893593) (.lf 11603206 12897974))) (.lf 17853001 17853001)) (.spT (.spC (.spT (.lf 10876529 10876529) (.lf 11586092 12876927)) (.spT (.lf 10859543 10859543) (.lf 11569112 12859947))) (.lf 17825375 17825375))) (.spC (.spT (.lf 23413677 23413677) (.lf 24710380 27536355)) (.spT (.lf 23391253 23391253) (.lf 24698349 27512294)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩) (by decide +kernel) c4_B2a_sub_53_p0 c4_B2a_sub_53_p1) c4_B2a_sub_53_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩) (by decide +kernel) c4_B2a_sub_53_p3 c4_B2a_sub_53_p4) c4_B2a_sub_53_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩) (by decide +kernel) c4_B2a_sub_53_p6 c4_B2a_sub_53_p7) c4_B2a_sub_53_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩) (by decide +kernel) c4_B2a_sub_53_p9 c4_B2a_sub_53_p10) c4_B2a_sub_53_p11)))

private theorem c4_B2a_sub_54_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10842634 10842634) (.lf 11553681 12837214)) (.spT (.lf 10825801 10825801) (.lf 11542431 12825964))) (.lf 17798047 17798047)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10809045 10809045) (.lf 11531225 12804112)) (.spT (.lf 10792364 10792364) (.lf 11508769 12792883))) (.lf 17771013 17771013)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23369118 23369118) (.lf 24681225 27477897)) (.spT (.lf 23347267 23347267) (.lf 24657075 27453747))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10775759 10775759) (.lf 11497508 12771621)) (.spT (.lf 10759228 10759228) (.lf 11486302 12754812))) (.lf 17744269 17744269)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10742771 10742771) (.lf 11463944 12738638)) (.spT (.lf 10726388 10726388) (.lf 11452760 12716269))) (.lf 17717811 17717811)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23325697 23325697) (.lf 24645147 27445495)) (.spT (.lf 23304403 23304403) (.lf 24633101 27421404))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10710078 10710078) (.lf 11441619 12711236)) (.spT (.lf 10693841 10693841) (.lf 11430457 12688911))) (.lf 17691635 17691635)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10677675 10677675) (.lf 11408164 12670070)) (.spT (.lf 10661582 10661582) (.lf 11402591 12658924))) (.lf 17665737 17665737)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23283382 23283382) (.lf 24609175 27396311)) (.spT (.lf 23262630 23262630) (.lf 24597152 27372267))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10645560 10645560) (.lf 11380342 12634144)) (.spT (.lf 10629609 10629609) (.lf 11369218 12623019))) (.lf 17640114 17640114)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10613728 10613728) (.lf 11352563 12606942)) (.spT (.lf 10597917 10597917) (.lf 11341461 12590288))) (.lf 17614762 17614762)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_54_p11 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23242144 23242144) (.lf 24573155 27352225)) (.spT (.lf 23221920 23221920) (.lf 24561157 27328228))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_54 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10842634 10842634) (.lf 11553681 12837214)) (.spT (.lf 10825801 10825801) (.lf 11542431 12825964))) (.lf 17798047 17798047)) (.spT (.spC (.spT (.lf 10809045 10809045) (.lf 11531225 12804112)) (.spT (.lf 10792364 10792364) (.lf 11508769 12792883))) (.lf 17771013 17771013))) (.spC (.spT (.lf 23369118 23369118) (.lf 24681225 27477897)) (.spT (.lf 23347267 23347267) (.lf 24657075 27453747)))) (.spT (.spC (.spT (.spC (.spT (.lf 10775759 10775759) (.lf 11497508 12771621)) (.spT (.lf 10759228 10759228) (.lf 11486302 12754812))) (.lf 17744269 17744269)) (.spT (.spC (.spT (.lf 10742771 10742771) (.lf 11463944 12738638)) (.spT (.lf 10726388 10726388) (.lf 11452760 12716269))) (.lf 17717811 17717811))) (.spC (.spT (.lf 23325697 23325697) (.lf 24645147 27445495)) (.spT (.lf 23304403 23304403) (.lf 24633101 27421404))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10710078 10710078) (.lf 11441619 12711236)) (.spT (.lf 10693841 10693841) (.lf 11430457 12688911))) (.lf 17691635 17691635)) (.spT (.spC (.spT (.lf 10677675 10677675) (.lf 11408164 12670070)) (.spT (.lf 10661582 10661582) (.lf 11402591 12658924))) (.lf 17665737 17665737))) (.spC (.spT (.lf 23283382 23283382) (.lf 24609175 27396311)) (.spT (.lf 23262630 23262630) (.lf 24597152 27372267)))) (.spT (.spC (.spT (.spC (.spT (.lf 10645560 10645560) (.lf 11380342 12634144)) (.spT (.lf 10629609 10629609) (.lf 11369218 12623019))) (.lf 17640114 17640114)) (.spT (.spC (.spT (.lf 10613728 10613728) (.lf 11352563 12606942)) (.spT (.lf 10597917 10597917) (.lf 11341461 12590288))) (.lf 17614762 17614762))) (.spC (.spT (.lf 23242144 23242144) (.lf 24573155 27352225)) (.spT (.lf 23221920 23221920) (.lf 24561157 27328228)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩) (by decide +kernel) c4_B2a_sub_54_p0 c4_B2a_sub_54_p1) c4_B2a_sub_54_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩) (by decide +kernel) c4_B2a_sub_54_p3 c4_B2a_sub_54_p4) c4_B2a_sub_54_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩) (by decide +kernel) c4_B2a_sub_54_p6 c4_B2a_sub_54_p7) c4_B2a_sub_54_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩) (by decide +kernel) c4_B2a_sub_54_p9 c4_B2a_sub_54_p10) c4_B2a_sub_54_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11424811 11424811) (.lf 12072644 13451371)) (.spT (.lf 11405241 11405241) (.lf 12049064 13427792))) (.lf 18273516 18273516)) (.spT (.spC (.spT (.lf 11385766 11385766) (.lf 12035165 13404907)) (.spT (.lf 11366385 11366385) (.lf 12023354 13393096))) (.lf 18241246 18241246))) (.spC (.spT (.lf 23760317 23760317) (.lf 24969328 27883015)) (.spT (.lf 23733391 23733391) (.lf 24945015 27858702)))) (.spT (.spC (.spT (.spC (.spT (.lf 11347099 11347099) (.lf 12005416 13363888)) (.spT (.lf 11327906 11327906) (.lf 11987881 13346353))) (.lf 18209340 18209340)) (.spT (.spC (.spT (.lf 11308805 11308805) (.lf 11968894 13329896)) (.spT (.lf 11289796 11289796) (.lf 11951328 13306473))) (.lf 18177792 18177792))) (.spC (.spT (.lf 23706819 23706819) (.lf 24928897 27836827)) (.spT (.lf 23680594 23680594) (.lf 24904481 27800203))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11270879 11270879) (.lf 11934754 13290034)) (.spT (.lf 11252052 11252052) (.lf 11917297 13266758))) (.lf 18146597 18146597)) (.spT (.spC (.spT (.lf 11233315 11233315) (.lf 11899783 13245613)) (.spT (.lf 11214668 11214668) (.lf 11888174 13234003))) (.lf 18115751 18115751))) (.spC (.spT (.lf 23654712 23654712) (.lf 24888526 27782389)) (.spT (.lf 23629167 23629167) (.lf 24876392 27758120)))) (.spT (.spC (.spT (.spC (.spT (.lf 11196109 11196109) (.lf 11871590 13208727)) (.spT (.lf 11177638 11177638) (.lf 11848426 13191354))) (.lf 18085247 18085247)) (.spT (.spC (.spT (.lf 11159255 11159255) (.lf 11836889 13173364)) (.spT (.lf 11140958 11140958) (.lf 11813770 13150245))) (.lf 18055082 18055082))) (.spC (.spT (.lf 23603955 23603955) (.lf 24856118 27729271)) (.spT (.lf 23579071 23579071) (.lf 24843976 27704986)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11122748 11122748) (.lf 11802026 13128439)) (.spT (.lf 11104624 11104624) (.lf 11790489 13116902))) (.lf 18025250 18025250)) (.spT (.spC (.spT (.lf 11086584 11086584) (.lf 11768733 13098853)) (.spT (.lf 11068629 11068629) (.lf 11757274 13075934))) (.lf 17995747 17995747))) (.spC (.spT (.lf 23554510 23554510) (.lf 24807141 27671687)) (.spT (.lf 23530268 23530268) (.lf 24795028 27647461)))) (.spT (.spC (.spT (.spC (.spT (.lf 11050757 11050757) (.lf 11745770 13059488)) (.spT (.lf 11032969 11032969) (.lf 11722896 13042332))) (.lf 17966567 17966567)) (.spT (.spC (.spT (.lf 11015264 11015264) (.lf 11711392 13024398)) (.spT (.lf 10997640 10997640) (.lf 11699977 13007276))) (.lf 17937708 17937708))) (.spC (.spT (.lf 23506339 23506339) (.lf 24770802 27633795)) (.spT (.lf 23482720 23482720) (.lf 24758719 27597545))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10980099 10980099) (.lf 11671482 12982939)) (.spT (.lf 10962638 10962638) (.lf 11665789 12965859))) (.lf 17909163 17909163)) (.spT (.spC (.spT (.lf 10945257 10945257) (.lf 11648620 12952361)) (.spT (.lf 10927957 10927957) (.lf 11631573 12929632))) (.lf 17880929 17880929))) (.spC (.spT (.lf 23459406 23459406) (.lf 24746636 27580830)) (.spT (.lf 23436393 23436393) (.lf 24722528 27556722)))) (.spT (.spC (.spT (.spC (.spT (.lf 10910736 10910736) (.lf 11614548 12914987)) (.spT (.lf 10893593 10893593) (.lf 11603206 12897974))) (.lf 17853001 17853001)) (.spT (.spC (.spT (.lf 10876529 10876529) (.lf 11586092 12876927)) (.spT (.lf 10859543 10859543) (.lf 11569112 12859947))) (.lf 17825375 17825375))) (.spC (.spT (.lf 23413677 23413677) (.lf 24710380 27536355)) (.spT (.lf 23391253 23391253) (.lf 24698349 27512294)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10842634 10842634) (.lf 11553681 12837214)) (.spT (.lf 10825801 10825801) (.lf 11542431 12825964))) (.lf 17798047 17798047)) (.spT (.spC (.spT (.lf 10809045 10809045) (.lf 11531225 12804112)) (.spT (.lf 10792364 10792364) (.lf 11508769 12792883))) (.lf 17771013 17771013))) (.spC (.spT (.lf 23369118 23369118) (.lf 24681225 27477897)) (.spT (.lf 23347267 23347267) (.lf 24657075 27453747)))) (.spT (.spC (.spT (.spC (.spT (.lf 10775759 10775759) (.lf 11497508 12771621)) (.spT (.lf 10759228 10759228) (.lf 11486302 12754812))) (.lf 17744269 17744269)) (.spT (.spC (.spT (.lf 10742771 10742771) (.lf 11463944 12738638)) (.spT (.lf 10726388 10726388) (.lf 11452760 12716269))) (.lf 17717811 17717811))) (.spC (.spT (.lf 23325697 23325697) (.lf 24645147 27445495)) (.spT (.lf 23304403 23304403) (.lf 24633101 27421404))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10710078 10710078) (.lf 11441619 12711236)) (.spT (.lf 10693841 10693841) (.lf 11430457 12688911))) (.lf 17691635 17691635)) (.spT (.spC (.spT (.lf 10677675 10677675) (.lf 11408164 12670070)) (.spT (.lf 10661582 10661582) (.lf 11402591 12658924))) (.lf 17665737 17665737))) (.spC (.spT (.lf 23283382 23283382) (.lf 24609175 27396311)) (.spT (.lf 23262630 23262630) (.lf 24597152 27372267)))) (.spT (.spC (.spT (.spC (.spT (.lf 10645560 10645560) (.lf 11380342 12634144)) (.spT (.lf 10629609 10629609) (.lf 11369218 12623019))) (.lf 17640114 17640114)) (.spT (.spC (.spT (.lf 10613728 10613728) (.lf 11352563 12606942)) (.spT (.lf 10597917 10597917) (.lf 11341461 12590288))) (.lf 17614762 17614762))) (.spC (.spT (.lf 23242144 23242144) (.lf 24573155 27352225)) (.spT (.lf 23221920 23221920) (.lf 24561157 27328228)))))) = true) :=
  ⟨c4_B2a_sub_52, c4_B2a_sub_53, c4_B2a_sub_54⟩

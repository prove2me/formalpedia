-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P05_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:11:40.934642+00:00
-- url     : https://prove2.me/submissions/b3209d39-21ba-4887-8083-b441feba5462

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

private theorem c4_B0a_sub_84_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 36619105 36880055) (.lf 36695258 36695258)) (.lf 46793806 46793806)) (.spT (.spC (.lf 36502245 36763274) (.spT (.lf 34107607 34107607) (.lf 36502245 36763274))) (.lf 46755763 46755763))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34075794 34075794) (.lf 36484387 36745495)) (.spT (.lf 34044573 34044573) (.lf 36448775 36709884))) (.lf 46720005 46720005)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34013932 34013932) (.lf 36426045 36689694)) (.spT (.lf 33983862 33983862) (.lf 36390508 36654156))) (.lf 46686447 46686447)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33954352 33954352) (.lf 36372834 36631573)) (.spT (.lf 33925392 33925392) (.lf 36337331 36596070))) (.lf 46655006 46655006)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33896972 33896972) (.lf 36319614 36578414)) (.spT (.lf 33869082 33869082) (.lf 36284146 36542946))) (.lf 46625604 46625604)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33841713 33841713) (.lf 36261508 36525317)) (.spT (.lf 33814855 33814855) (.lf 36243811 36489922))) (.lf 46598168 46598168)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33788500 33788500) (.lf 36226114 36469818)) (.spT (.lf 33762639 33762639) (.lf 36190754 36452139))) (.lf 46572625 46572625)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33737264 33737264) (.lf 36173056 36432140)) (.spT (.lf 33712365 33712365) (.lf 36155394 36396814))) (.lf 46548909 46548909)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33687935 33687935) (.lf 36132766 36374226)) (.spT (.lf 33663966 33663966) (.lf 36115132 36356592))) (.lf 46526955 46526955)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33640449 33640449) (.lf 36097514 36339053)) (.spT (.lf 33617378 33617378) (.lf 36079897 36321436))) (.lf 46506701 46506701)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33594744 33594744) (.lf 36044672 36303858)) (.spT (.lf 33572541 33572541) (.lf 36027063 36268641))) (.lf 46488088 46488088)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33550761 33550761) (.lf 36022094 36263711)) (.spT (.lf 33529397 33529397) (.lf 36004514 36246131))) (.lf 46471061 46471061)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33508443 33508443) (.lf 35969370 36211066)) (.spT (.lf 33487891 33487891) (.lf 35951807 36193503))) (.lf 46455565 46455565)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33467736 33467736) (.lf 35949281 36191016)) (.spT (.lf 33447969 33447969) (.lf 35931736 36173471))) (.lf 46441548 46441548)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_84_p14 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33428587 33428587) (.lf 35911674 36153448)) (.spT (.lf 33409581 33409581) (.lf 35894147 36135921))) (.lf 46428963 46428963)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_84 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 36619105 36880055) (.lf 36695258 36695258)) (.lf 46793806 46793806)) (.spT (.spC (.lf 36502245 36763274) (.spT (.lf 34107607 34107607) (.lf 36502245 36763274))) (.lf 46755763 46755763))) (.spC (.spT (.spC (.spT (.lf 34075794 34075794) (.lf 36484387 36745495)) (.spT (.lf 34044573 34044573) (.lf 36448775 36709884))) (.lf 46720005 46720005)) (.spT (.spC (.spT (.lf 34013932 34013932) (.lf 36426045 36689694)) (.spT (.lf 33983862 33983862) (.lf 36390508 36654156))) (.lf 46686447 46686447)))) (.spC (.spC (.spT (.spC (.spT (.lf 33954352 33954352) (.lf 36372834 36631573)) (.spT (.lf 33925392 33925392) (.lf 36337331 36596070))) (.lf 46655006 46655006)) (.spT (.spC (.spT (.lf 33896972 33896972) (.lf 36319614 36578414)) (.spT (.lf 33869082 33869082) (.lf 36284146 36542946))) (.lf 46625604 46625604))) (.spC (.spT (.spC (.spT (.lf 33841713 33841713) (.lf 36261508 36525317)) (.spT (.lf 33814855 33814855) (.lf 36243811 36489922))) (.lf 46598168 46598168)) (.spT (.spC (.spT (.lf 33788500 33788500) (.lf 36226114 36469818)) (.spT (.lf 33762639 33762639) (.lf 36190754 36452139))) (.lf 46572625 46572625))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33737264 33737264) (.lf 36173056 36432140)) (.spT (.lf 33712365 33712365) (.lf 36155394 36396814))) (.lf 46548909 46548909)) (.spT (.spC (.spT (.lf 33687935 33687935) (.lf 36132766 36374226)) (.spT (.lf 33663966 33663966) (.lf 36115132 36356592))) (.lf 46526955 46526955))) (.spC (.spT (.spC (.spT (.lf 33640449 33640449) (.lf 36097514 36339053)) (.spT (.lf 33617378 33617378) (.lf 36079897 36321436))) (.lf 46506701 46506701)) (.spT (.spC (.spT (.lf 33594744 33594744) (.lf 36044672 36303858)) (.spT (.lf 33572541 33572541) (.lf 36027063 36268641))) (.lf 46488088 46488088)))) (.spC (.spC (.spT (.spC (.spT (.lf 33550761 33550761) (.lf 36022094 36263711)) (.spT (.lf 33529397 33529397) (.lf 36004514 36246131))) (.lf 46471061 46471061)) (.spT (.spC (.spT (.lf 33508443 33508443) (.lf 35969370 36211066)) (.spT (.lf 33487891 33487891) (.lf 35951807 36193503))) (.lf 46455565 46455565))) (.spC (.spT (.spC (.spT (.lf 33467736 33467736) (.lf 35949281 36191016)) (.spT (.lf 33447969 33447969) (.lf 35931736 36173471))) (.lf 46441548 46441548)) (.spT (.spC (.spT (.lf 33428587 33428587) (.lf 35911674 36153448)) (.spT (.lf 33409581 33409581) (.lf 35894147 36135921))) (.lf 46428963 46428963)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) c4_B0a_sub_84_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) c4_B0a_sub_84_p1 c4_B0a_sub_84_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B0a_sub_84_p3 c4_B0a_sub_84_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B0a_sub_84_p5 c4_B0a_sub_84_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B0a_sub_84_p7 c4_B0a_sub_84_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B0a_sub_84_p9 c4_B0a_sub_84_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B0a_sub_84_p11 c4_B0a_sub_84_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B0a_sub_84_p13 c4_B0a_sub_84_p14))))

private theorem c4_B0a_sub_85_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33390947 33390947) (.lf 35875663 36120100)) (.spT (.lf 33372678 33372678) (.lf 35858163 36102599))) (.lf 46417761 46417761)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33354768 33354768) (.lf 35840663 36085127)) (.spT (.lf 33337212 33337212) (.lf 35823171 36067635))) (.lf 46407897 46407897)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33320005 33320005) (.lf 35823162 36062590)) (.spT (.lf 33303140 33303140) (.lf 35805679 36045107))) (.lf 46399329 46399329)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33286613 33286613) (.lf 35788204 36027663)) (.spT (.lf 33270418 33270418) (.lf 35770730 36010188))) (.lf 46392014 46392014)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33254551 33254551) (.lf 35753280 35995299)) (.spT (.lf 33239005 33239005) (.lf 35753280 35995299))) (.lf 46385913 46385913)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33223777 33223777) (.lf 35730726 35972784)) (.spT (.lf 33208862 33208862) (.lf 35730726 35955346))) (.lf 46380988 46380988)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33194254 33194254) (.lf 35713288 35952788)) (.spT (.lf 33179949 33179949) (.lf 35695850 35935350))) (.lf 46377201 46377201)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33165943 33165943) (.lf 35690706 35912806)) (.spT (.lf 33152232 33152232) (.lf 35673295 35912806))) (.lf 46374519 46374519)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33138810 33138810) (.lf 35673295 35895386)) (.spT (.lf 33125674 33125674) (.lf 35655885 35895386))) (.lf 46372907 46372907)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33112819 33112819) (.lf 35655885 35878015)) (.spT (.lf 33100241 33100241) (.lf 35638484 35878015))) (.lf 46372332 46372332)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33087937 33087937) (.lf 35621074 35860605)) (.spT (.lf 33075902 33075902) (.lf 35621074 35843204))) (.lf 46372764 46372764)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33064133 33064133) (.lf 35603689 35843251)) (.spT (.lf 33052625 33052625) (.lf 35603689 35825858))) (.lf 46374173 46374173)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33041375 33041375) (.lf 35586296 35825858)) (.spT (.lf 33030379 33030379) (.lf 35586296 35808465))) (.lf 46376529 46376529)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33019634 33019634) (.lf 35575922 35803317)) (.spT (.lf 33009136 33009136) (.lf 35575922 35803317))) (.lf 46379804 46379804)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p14 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32998882 32998882) (.lf 35558560 35785991)) (.spT (.lf 32988868 32988868) (.lf 35558560 35785991))) (.lf 46383973 46383973)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_85_p15 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32979091 32979091) (.lf 35541214 35768645)) (.spT (.lf 32969548 32969548) (.lf 35541214 35768645))) (.lf 46389010 46389010)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_85 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33390947 33390947) (.lf 35875663 36120100)) (.spT (.lf 33372678 33372678) (.lf 35858163 36102599))) (.lf 46417761 46417761)) (.spT (.spC (.spT (.lf 33354768 33354768) (.lf 35840663 36085127)) (.spT (.lf 33337212 33337212) (.lf 35823171 36067635))) (.lf 46407897 46407897))) (.spC (.spT (.spC (.spT (.lf 33320005 33320005) (.lf 35823162 36062590)) (.spT (.lf 33303140 33303140) (.lf 35805679 36045107))) (.lf 46399329 46399329)) (.spT (.spC (.spT (.lf 33286613 33286613) (.lf 35788204 36027663)) (.spT (.lf 33270418 33270418) (.lf 35770730 36010188))) (.lf 46392014 46392014)))) (.spC (.spC (.spT (.spC (.spT (.lf 33254551 33254551) (.lf 35753280 35995299)) (.spT (.lf 33239005 33239005) (.lf 35753280 35995299))) (.lf 46385913 46385913)) (.spT (.spC (.spT (.lf 33223777 33223777) (.lf 35730726 35972784)) (.spT (.lf 33208862 33208862) (.lf 35730726 35955346))) (.lf 46380988 46380988))) (.spC (.spT (.spC (.spT (.lf 33194254 33194254) (.lf 35713288 35952788)) (.spT (.lf 33179949 33179949) (.lf 35695850 35935350))) (.lf 46377201 46377201)) (.spT (.spC (.spT (.lf 33165943 33165943) (.lf 35690706 35912806)) (.spT (.lf 33152232 33152232) (.lf 35673295 35912806))) (.lf 46374519 46374519))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33138810 33138810) (.lf 35673295 35895386)) (.spT (.lf 33125674 33125674) (.lf 35655885 35895386))) (.lf 46372907 46372907)) (.spT (.spC (.spT (.lf 33112819 33112819) (.lf 35655885 35878015)) (.spT (.lf 33100241 33100241) (.lf 35638484 35878015))) (.lf 46372332 46372332))) (.spC (.spT (.spC (.spT (.lf 33087937 33087937) (.lf 35621074 35860605)) (.spT (.lf 33075902 33075902) (.lf 35621074 35843204))) (.lf 46372764 46372764)) (.spT (.spC (.spT (.lf 33064133 33064133) (.lf 35603689 35843251)) (.spT (.lf 33052625 33052625) (.lf 35603689 35825858))) (.lf 46374173 46374173)))) (.spC (.spC (.spT (.spC (.spT (.lf 33041375 33041375) (.lf 35586296 35825858)) (.spT (.lf 33030379 33030379) (.lf 35586296 35808465))) (.lf 46376529 46376529)) (.spT (.spC (.spT (.lf 33019634 33019634) (.lf 35575922 35803317)) (.spT (.lf 33009136 33009136) (.lf 35575922 35803317))) (.lf 46379804 46379804))) (.spC (.spT (.spC (.spT (.lf 32998882 32998882) (.lf 35558560 35785991)) (.spT (.lf 32988868 32988868) (.lf 35558560 35785991))) (.lf 46383973 46383973)) (.spT (.spC (.spT (.lf 32979091 32979091) (.lf 35541214 35768645)) (.spT (.lf 32969548 32969548) (.lf 35541214 35768645))) (.lf 46389010 46389010)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B0a_sub_85_p0 c4_B0a_sub_85_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B0a_sub_85_p2 c4_B0a_sub_85_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B0a_sub_85_p4 c4_B0a_sub_85_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B0a_sub_85_p6 c4_B0a_sub_85_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B0a_sub_85_p8 c4_B0a_sub_85_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B0a_sub_85_p10 c4_B0a_sub_85_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B0a_sub_85_p12 c4_B0a_sub_85_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B0a_sub_85_p14 c4_B0a_sub_85_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 36619105 36880055) (.lf 36695258 36695258)) (.lf 46793806 46793806)) (.spT (.spC (.lf 36502245 36763274) (.spT (.lf 34107607 34107607) (.lf 36502245 36763274))) (.lf 46755763 46755763))) (.spC (.spT (.spC (.spT (.lf 34075794 34075794) (.lf 36484387 36745495)) (.spT (.lf 34044573 34044573) (.lf 36448775 36709884))) (.lf 46720005 46720005)) (.spT (.spC (.spT (.lf 34013932 34013932) (.lf 36426045 36689694)) (.spT (.lf 33983862 33983862) (.lf 36390508 36654156))) (.lf 46686447 46686447)))) (.spC (.spC (.spT (.spC (.spT (.lf 33954352 33954352) (.lf 36372834 36631573)) (.spT (.lf 33925392 33925392) (.lf 36337331 36596070))) (.lf 46655006 46655006)) (.spT (.spC (.spT (.lf 33896972 33896972) (.lf 36319614 36578414)) (.spT (.lf 33869082 33869082) (.lf 36284146 36542946))) (.lf 46625604 46625604))) (.spC (.spT (.spC (.spT (.lf 33841713 33841713) (.lf 36261508 36525317)) (.spT (.lf 33814855 33814855) (.lf 36243811 36489922))) (.lf 46598168 46598168)) (.spT (.spC (.spT (.lf 33788500 33788500) (.lf 36226114 36469818)) (.spT (.lf 33762639 33762639) (.lf 36190754 36452139))) (.lf 46572625 46572625))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33737264 33737264) (.lf 36173056 36432140)) (.spT (.lf 33712365 33712365) (.lf 36155394 36396814))) (.lf 46548909 46548909)) (.spT (.spC (.spT (.lf 33687935 33687935) (.lf 36132766 36374226)) (.spT (.lf 33663966 33663966) (.lf 36115132 36356592))) (.lf 46526955 46526955))) (.spC (.spT (.spC (.spT (.lf 33640449 33640449) (.lf 36097514 36339053)) (.spT (.lf 33617378 33617378) (.lf 36079897 36321436))) (.lf 46506701 46506701)) (.spT (.spC (.spT (.lf 33594744 33594744) (.lf 36044672 36303858)) (.spT (.lf 33572541 33572541) (.lf 36027063 36268641))) (.lf 46488088 46488088)))) (.spC (.spC (.spT (.spC (.spT (.lf 33550761 33550761) (.lf 36022094 36263711)) (.spT (.lf 33529397 33529397) (.lf 36004514 36246131))) (.lf 46471061 46471061)) (.spT (.spC (.spT (.lf 33508443 33508443) (.lf 35969370 36211066)) (.spT (.lf 33487891 33487891) (.lf 35951807 36193503))) (.lf 46455565 46455565))) (.spC (.spT (.spC (.spT (.lf 33467736 33467736) (.lf 35949281 36191016)) (.spT (.lf 33447969 33447969) (.lf 35931736 36173471))) (.lf 46441548 46441548)) (.spT (.spC (.spT (.lf 33428587 33428587) (.lf 35911674 36153448)) (.spT (.lf 33409581 33409581) (.lf 35894147 36135921))) (.lf 46428963 46428963)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33390947 33390947) (.lf 35875663 36120100)) (.spT (.lf 33372678 33372678) (.lf 35858163 36102599))) (.lf 46417761 46417761)) (.spT (.spC (.spT (.lf 33354768 33354768) (.lf 35840663 36085127)) (.spT (.lf 33337212 33337212) (.lf 35823171 36067635))) (.lf 46407897 46407897))) (.spC (.spT (.spC (.spT (.lf 33320005 33320005) (.lf 35823162 36062590)) (.spT (.lf 33303140 33303140) (.lf 35805679 36045107))) (.lf 46399329 46399329)) (.spT (.spC (.spT (.lf 33286613 33286613) (.lf 35788204 36027663)) (.spT (.lf 33270418 33270418) (.lf 35770730 36010188))) (.lf 46392014 46392014)))) (.spC (.spC (.spT (.spC (.spT (.lf 33254551 33254551) (.lf 35753280 35995299)) (.spT (.lf 33239005 33239005) (.lf 35753280 35995299))) (.lf 46385913 46385913)) (.spT (.spC (.spT (.lf 33223777 33223777) (.lf 35730726 35972784)) (.spT (.lf 33208862 33208862) (.lf 35730726 35955346))) (.lf 46380988 46380988))) (.spC (.spT (.spC (.spT (.lf 33194254 33194254) (.lf 35713288 35952788)) (.spT (.lf 33179949 33179949) (.lf 35695850 35935350))) (.lf 46377201 46377201)) (.spT (.spC (.spT (.lf 33165943 33165943) (.lf 35690706 35912806)) (.spT (.lf 33152232 33152232) (.lf 35673295 35912806))) (.lf 46374519 46374519))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33138810 33138810) (.lf 35673295 35895386)) (.spT (.lf 33125674 33125674) (.lf 35655885 35895386))) (.lf 46372907 46372907)) (.spT (.spC (.spT (.lf 33112819 33112819) (.lf 35655885 35878015)) (.spT (.lf 33100241 33100241) (.lf 35638484 35878015))) (.lf 46372332 46372332))) (.spC (.spT (.spC (.spT (.lf 33087937 33087937) (.lf 35621074 35860605)) (.spT (.lf 33075902 33075902) (.lf 35621074 35843204))) (.lf 46372764 46372764)) (.spT (.spC (.spT (.lf 33064133 33064133) (.lf 35603689 35843251)) (.spT (.lf 33052625 33052625) (.lf 35603689 35825858))) (.lf 46374173 46374173)))) (.spC (.spC (.spT (.spC (.spT (.lf 33041375 33041375) (.lf 35586296 35825858)) (.spT (.lf 33030379 33030379) (.lf 35586296 35808465))) (.lf 46376529 46376529)) (.spT (.spC (.spT (.lf 33019634 33019634) (.lf 35575922 35803317)) (.spT (.lf 33009136 33009136) (.lf 35575922 35803317))) (.lf 46379804 46379804))) (.spC (.spT (.spC (.spT (.lf 32998882 32998882) (.lf 35558560 35785991)) (.spT (.lf 32988868 32988868) (.lf 35558560 35785991))) (.lf 46383973 46383973)) (.spT (.spC (.spT (.lf 32979091 32979091) (.lf 35541214 35768645)) (.spT (.lf 32969548 32969548) (.lf 35541214 35768645))) (.lf 46389010 46389010)))))) = true) :=
  ⟨c4_B0a_sub_84, c4_B0a_sub_85⟩

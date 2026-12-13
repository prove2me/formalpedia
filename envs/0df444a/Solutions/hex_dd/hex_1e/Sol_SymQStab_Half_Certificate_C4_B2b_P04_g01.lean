-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:25.652393+00:00
-- url     : https://prove2.me/submissions/b2237606-6222-4a2b-83b9-528fe419c55b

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_82_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16185476 16185476) (.lf 17497796 19694813)) (.spT (.lf 16153667 16153667) (.lf 17463588 19652052))) (.lf 27187309 30622989)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16122085 16122085) (.lf 17429512 19623063)) (.spT (.lf 16090727 16090727) (.lf 17412441 19580385))) (.lf 27134260 30546987)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16059590 16059590) (.lf 17385263 19551739)) (.spT (.lf 16028674 16028674) (.lf 17351374 19509377))) (.lf 27068143 30457687)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15997975 15997975) (.lf 17325978 19480748)) (.spT (.lf 15967492 15967492) (.lf 17309074 19446942))) (.lf 27002156 30368562)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p4 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15937223 15937223) (.lf 17275036 19410552)) (.spT (.lf 15907165 15907165) (.lf 17249730 19376812))) (.lf 26949056 30303272)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p5 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15877316 15877316) (.lf 17224491 19339633)) (.spT (.lf 15847675 15847675) (.lf 17207654 19305959))) (.lf 26896472 30227936)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p6 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15818239 15818239) (.lf 17173049 19277518)) (.spT (.lf 15789007 15789007) (.lf 17147917 19244010))) (.lf 26830896 30182315)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p7 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15759976 15759976) (.lf 17122802 19215319)) (.spT (.lf 15731146 15731146) (.lf 17106081 19190237))) (.lf 26821432 30107188)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p8 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15702513 15702513) (.lf 17073386 19148464)) (.spT (.lf 15674076 15674076) (.lf 17056704 19115101))) (.lf 26757090 30030886)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p9 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15645833 15645833) (.lf 17022275 19077139)) (.spT (.lf 15617783 15617783) (.lf 17005668 19052228))) (.lf 26747609 29998851)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p10 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15589923 15589923) (.lf 16980709 19023634)) (.spT (.lf 15562252 15562252) (.lf 16955847 18990484))) (.lf 26695317 29923994)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p11 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15534768 15534768) (.lf 16931026 18964736)) (.spT (.lf 15507470 15507470) (.lf 16914491 18939934))) (.lf 26630206 29846776)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p12 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15480356 15480356) (.lf 16889939 18905896)) (.spT (.lf 15453423 15453423) (.lf 16865185 18864641))) (.lf 26578560 29783334)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p13 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15426671 15426671) (.lf 16840517 18842025)) (.spT (.lf 15400098 15400098) (.lf 16824039 18809069))) (.lf 26539683 29711792)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p14 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14296598 16026310) (.lf 16788665 18780700)) (.spT (.lf 14282663 16004449) (.lf 16772302 18756155))) (.lf 26487924 29648358)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_82_p15 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14268702 15978914) (.lf 16755907 18727930)) (.spT (.lf 14247841 15950270) (.lf 16731410 18695267))) (.lf 26520701 29658844)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_82 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16185476 16185476) (.lf 17497796 19694813)) (.spT (.lf 16153667 16153667) (.lf 17463588 19652052))) (.lf 27187309 30622989)) (.spT (.spC (.spT (.lf 16122085 16122085) (.lf 17429512 19623063)) (.spT (.lf 16090727 16090727) (.lf 17412441 19580385))) (.lf 27134260 30546987))) (.spC (.spT (.spC (.spT (.lf 16059590 16059590) (.lf 17385263 19551739)) (.spT (.lf 16028674 16028674) (.lf 17351374 19509377))) (.lf 27068143 30457687)) (.spT (.spC (.spT (.lf 15997975 15997975) (.lf 17325978 19480748)) (.spT (.lf 15967492 15967492) (.lf 17309074 19446942))) (.lf 27002156 30368562)))) (.spC (.spC (.spT (.spC (.spT (.lf 15937223 15937223) (.lf 17275036 19410552)) (.spT (.lf 15907165 15907165) (.lf 17249730 19376812))) (.lf 26949056 30303272)) (.spT (.spC (.spT (.lf 15877316 15877316) (.lf 17224491 19339633)) (.spT (.lf 15847675 15847675) (.lf 17207654 19305959))) (.lf 26896472 30227936))) (.spC (.spT (.spC (.spT (.lf 15818239 15818239) (.lf 17173049 19277518)) (.spT (.lf 15789007 15789007) (.lf 17147917 19244010))) (.lf 26830896 30182315)) (.spT (.spC (.spT (.lf 15759976 15759976) (.lf 17122802 19215319)) (.spT (.lf 15731146 15731146) (.lf 17106081 19190237))) (.lf 26821432 30107188))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15702513 15702513) (.lf 17073386 19148464)) (.spT (.lf 15674076 15674076) (.lf 17056704 19115101))) (.lf 26757090 30030886)) (.spT (.spC (.spT (.lf 15645833 15645833) (.lf 17022275 19077139)) (.spT (.lf 15617783 15617783) (.lf 17005668 19052228))) (.lf 26747609 29998851))) (.spC (.spT (.spC (.spT (.lf 15589923 15589923) (.lf 16980709 19023634)) (.spT (.lf 15562252 15562252) (.lf 16955847 18990484))) (.lf 26695317 29923994)) (.spT (.spC (.spT (.lf 15534768 15534768) (.lf 16931026 18964736)) (.spT (.lf 15507470 15507470) (.lf 16914491 18939934))) (.lf 26630206 29846776)))) (.spC (.spC (.spT (.spC (.spT (.lf 15480356 15480356) (.lf 16889939 18905896)) (.spT (.lf 15453423 15453423) (.lf 16865185 18864641))) (.lf 26578560 29783334)) (.spT (.spC (.spT (.lf 15426671 15426671) (.lf 16840517 18842025)) (.spT (.lf 15400098 15400098) (.lf 16824039 18809069))) (.lf 26539683 29711792))) (.spC (.spT (.spC (.spT (.lf 14296598 16026310) (.lf 16788665 18780700)) (.spT (.lf 14282663 16004449) (.lf 16772302 18756155))) (.lf 26487924 29648358)) (.spT (.spC (.spT (.lf 14268702 15978914) (.lf 16755907 18727930)) (.spT (.lf 14247841 15950270) (.lf 16731410 18695267))) (.lf 26520701 29658844)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B2b_sub_82_p0 c4_B2b_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B2b_sub_82_p2 c4_B2b_sub_82_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B2b_sub_82_p4 c4_B2b_sub_82_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B2b_sub_82_p6 c4_B2b_sub_82_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B2b_sub_82_p8 c4_B2b_sub_82_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B2b_sub_82_p10 c4_B2b_sub_82_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B2b_sub_82_p12 c4_B2b_sub_82_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B2b_sub_82_p14 c4_B2b_sub_82_p15))))

private theorem c4_B2b_sub_83_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14224677 15927680) (.lf 16704207 18668214)) (.spT (.lf 14210799 15905908) (.lf 16687911 18643768))) (.lf 26464666 29592329)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14189992 15875805) (.lf 16663477 18609657)) (.spT (.lf 14176135 15854066) (.lf 16647204 18585248))) (.lf 26425919 29542187)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14155443 15830143) (.lf 16622906 18557339)) (.spT (.lf 14141613 15808446) (.lf 16606665 18532977))) (.lf 26374456 29468579)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14120921 15784497) (.lf 16582366 18505041)) (.spT (.lf 14107118 15754737) (.lf 16566157 18472622))) (.lf 26322994 29394991)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p4 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14083709 15733619) (.lf 16538668 18446994)) (.spT (.lf 14063149 15713436) (.lf 16514524 18422850))) (.lf 26271330 29331707)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p5 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14056255 15693867) (.lf 16506428 18401953)) (.spT (.lf 14035725 15665678) (.lf 16482320 18369808))) (.lf 26232885 29281956)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p6 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14017685 15579708) (.lf 16461135 18344664)) (.spT (.lf 14003956 15614409) (.lf 16445012 18312419))) (.spC (.lf 26265117 29302631) (.lf 26265117 29302631))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p7 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13977913 15580728) (.lf 16414430 18273721)) (.spT (.lf 13964342 15503350) (.lf 16398493 18257784))) (.lf 26143402 29232068)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p8 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13954039 15490676) (.lf 16386394 18243078)) (.spT (.lf 13933618 15526646) (.lf 16362414 18211104))) (.spC (.lf 26176032 29180108) (.lf 26176032 29180108))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p9 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13920025 15509350) (.lf 16346451 18191190)) (.spT (.lf 13899634 15481352) (.lf 16322506 18159263))) (.spC (.lf 26137726 29120196) (.lf 26137726 29120196))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p10 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13886050 15458478) (.lf 16306554 18133772)) (.spT (.lf 13872476 15437183) (.lf 16290614 18109862))) (.spC (.lf 26099420 29070672) (.lf 26099420 29070672))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p11 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13852182 15415985) (.lf 16266782 18084754)) (.spT (.lf 13845408 15393427) (.lf 19975318 19975318))) (.spC (.lf 26048494 29008268) (.lf 26048494 29008268))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p12 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13825100 15377475) (.lf 19954627 19954627)) (.spT (.lf 13684861 15229541) (.lf 19934090 19934090))) (.spC (.lf 26010287 28948518) (.lf 26010287 28948518))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p13 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13662039 15206576) (.lf 19913704 19913704)) (.spT (.lf 13648723 15193507) (.lf 19893470 19893470))) (.spC (.spT (.lf 25170411 25170411) (.lf 26029212 28945963)) (.spT (.lf 25151544 25151544) (.lf 26029212 28920519)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p14 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13635407 15162227) (.lf 19873384 19873384)) (.spT (.lf 13622117 15149184) (.lf 19853447 19853447))) (.spC (.spT (.lf 25132841 25132841) (.lf 26003867 28906816)) (.spT (.lf 25114301 25114301) (.lf 25991170 28881422)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_83_p15 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13671818 15131837) (.lf 19833658 19833658)) (.spT (.lf 13651811 15167334) (.lf 19814014 19814014))) (.spC (.spT (.lf 25095923 25095923) (.lf 25978472 28860299)) (.spT (.lf 25077705 25077705) (.lf 25978472 28847614)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_83 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14224677 15927680) (.lf 16704207 18668214)) (.spT (.lf 14210799 15905908) (.lf 16687911 18643768))) (.lf 26464666 29592329)) (.spT (.spC (.spT (.lf 14189992 15875805) (.lf 16663477 18609657)) (.spT (.lf 14176135 15854066) (.lf 16647204 18585248))) (.lf 26425919 29542187))) (.spC (.spT (.spC (.spT (.lf 14155443 15830143) (.lf 16622906 18557339)) (.spT (.lf 14141613 15808446) (.lf 16606665 18532977))) (.lf 26374456 29468579)) (.spT (.spC (.spT (.lf 14120921 15784497) (.lf 16582366 18505041)) (.spT (.lf 14107118 15754737) (.lf 16566157 18472622))) (.lf 26322994 29394991)))) (.spC (.spC (.spT (.spC (.spT (.lf 14083709 15733619) (.lf 16538668 18446994)) (.spT (.lf 14063149 15713436) (.lf 16514524 18422850))) (.lf 26271330 29331707)) (.spT (.spC (.spT (.lf 14056255 15693867) (.lf 16506428 18401953)) (.spT (.lf 14035725 15665678) (.lf 16482320 18369808))) (.lf 26232885 29281956))) (.spC (.spT (.spC (.spT (.lf 14017685 15579708) (.lf 16461135 18344664)) (.spT (.lf 14003956 15614409) (.lf 16445012 18312419))) (.spC (.lf 26265117 29302631) (.lf 26265117 29302631))) (.spT (.spC (.spT (.lf 13977913 15580728) (.lf 16414430 18273721)) (.spT (.lf 13964342 15503350) (.lf 16398493 18257784))) (.lf 26143402 29232068))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13954039 15490676) (.lf 16386394 18243078)) (.spT (.lf 13933618 15526646) (.lf 16362414 18211104))) (.spC (.lf 26176032 29180108) (.lf 26176032 29180108))) (.spT (.spC (.spT (.lf 13920025 15509350) (.lf 16346451 18191190)) (.spT (.lf 13899634 15481352) (.lf 16322506 18159263))) (.spC (.lf 26137726 29120196) (.lf 26137726 29120196)))) (.spC (.spT (.spC (.spT (.lf 13886050 15458478) (.lf 16306554 18133772)) (.spT (.lf 13872476 15437183) (.lf 16290614 18109862))) (.spC (.lf 26099420 29070672) (.lf 26099420 29070672))) (.spT (.spC (.spT (.lf 13852182 15415985) (.lf 16266782 18084754)) (.spT (.lf 13845408 15393427) (.lf 19975318 19975318))) (.spC (.lf 26048494 29008268) (.lf 26048494 29008268))))) (.spC (.spC (.spT (.spC (.spT (.lf 13825100 15377475) (.lf 19954627 19954627)) (.spT (.lf 13684861 15229541) (.lf 19934090 19934090))) (.spC (.lf 26010287 28948518) (.lf 26010287 28948518))) (.spT (.spC (.spT (.lf 13662039 15206576) (.lf 19913704 19913704)) (.spT (.lf 13648723 15193507) (.lf 19893470 19893470))) (.spC (.spT (.lf 25170411 25170411) (.lf 26029212 28945963)) (.spT (.lf 25151544 25151544) (.lf 26029212 28920519))))) (.spC (.spT (.spC (.spT (.lf 13635407 15162227) (.lf 19873384 19873384)) (.spT (.lf 13622117 15149184) (.lf 19853447 19853447))) (.spC (.spT (.lf 25132841 25132841) (.lf 26003867 28906816)) (.spT (.lf 25114301 25114301) (.lf 25991170 28881422)))) (.spT (.spC (.spT (.lf 13671818 15131837) (.lf 19833658 19833658)) (.spT (.lf 13651811 15167334) (.lf 19814014 19814014))) (.spC (.spT (.lf 25095923 25095923) (.lf 25978472 28860299)) (.spT (.lf 25077705 25077705) (.lf 25978472 28847614)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B2b_sub_83_p0 c4_B2b_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B2b_sub_83_p2 c4_B2b_sub_83_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B2b_sub_83_p4 c4_B2b_sub_83_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B2b_sub_83_p6 c4_B2b_sub_83_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B2b_sub_83_p8 c4_B2b_sub_83_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B2b_sub_83_p10 c4_B2b_sub_83_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B2b_sub_83_p12 c4_B2b_sub_83_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B2b_sub_83_p14 c4_B2b_sub_83_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16185476 16185476) (.lf 17497796 19694813)) (.spT (.lf 16153667 16153667) (.lf 17463588 19652052))) (.lf 27187309 30622989)) (.spT (.spC (.spT (.lf 16122085 16122085) (.lf 17429512 19623063)) (.spT (.lf 16090727 16090727) (.lf 17412441 19580385))) (.lf 27134260 30546987))) (.spC (.spT (.spC (.spT (.lf 16059590 16059590) (.lf 17385263 19551739)) (.spT (.lf 16028674 16028674) (.lf 17351374 19509377))) (.lf 27068143 30457687)) (.spT (.spC (.spT (.lf 15997975 15997975) (.lf 17325978 19480748)) (.spT (.lf 15967492 15967492) (.lf 17309074 19446942))) (.lf 27002156 30368562)))) (.spC (.spC (.spT (.spC (.spT (.lf 15937223 15937223) (.lf 17275036 19410552)) (.spT (.lf 15907165 15907165) (.lf 17249730 19376812))) (.lf 26949056 30303272)) (.spT (.spC (.spT (.lf 15877316 15877316) (.lf 17224491 19339633)) (.spT (.lf 15847675 15847675) (.lf 17207654 19305959))) (.lf 26896472 30227936))) (.spC (.spT (.spC (.spT (.lf 15818239 15818239) (.lf 17173049 19277518)) (.spT (.lf 15789007 15789007) (.lf 17147917 19244010))) (.lf 26830896 30182315)) (.spT (.spC (.spT (.lf 15759976 15759976) (.lf 17122802 19215319)) (.spT (.lf 15731146 15731146) (.lf 17106081 19190237))) (.lf 26821432 30107188))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15702513 15702513) (.lf 17073386 19148464)) (.spT (.lf 15674076 15674076) (.lf 17056704 19115101))) (.lf 26757090 30030886)) (.spT (.spC (.spT (.lf 15645833 15645833) (.lf 17022275 19077139)) (.spT (.lf 15617783 15617783) (.lf 17005668 19052228))) (.lf 26747609 29998851))) (.spC (.spT (.spC (.spT (.lf 15589923 15589923) (.lf 16980709 19023634)) (.spT (.lf 15562252 15562252) (.lf 16955847 18990484))) (.lf 26695317 29923994)) (.spT (.spC (.spT (.lf 15534768 15534768) (.lf 16931026 18964736)) (.spT (.lf 15507470 15507470) (.lf 16914491 18939934))) (.lf 26630206 29846776)))) (.spC (.spC (.spT (.spC (.spT (.lf 15480356 15480356) (.lf 16889939 18905896)) (.spT (.lf 15453423 15453423) (.lf 16865185 18864641))) (.lf 26578560 29783334)) (.spT (.spC (.spT (.lf 15426671 15426671) (.lf 16840517 18842025)) (.spT (.lf 15400098 15400098) (.lf 16824039 18809069))) (.lf 26539683 29711792))) (.spC (.spT (.spC (.spT (.lf 14296598 16026310) (.lf 16788665 18780700)) (.spT (.lf 14282663 16004449) (.lf 16772302 18756155))) (.lf 26487924 29648358)) (.spT (.spC (.spT (.lf 14268702 15978914) (.lf 16755907 18727930)) (.spT (.lf 14247841 15950270) (.lf 16731410 18695267))) (.lf 26520701 29658844)))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14224677 15927680) (.lf 16704207 18668214)) (.spT (.lf 14210799 15905908) (.lf 16687911 18643768))) (.lf 26464666 29592329)) (.spT (.spC (.spT (.lf 14189992 15875805) (.lf 16663477 18609657)) (.spT (.lf 14176135 15854066) (.lf 16647204 18585248))) (.lf 26425919 29542187))) (.spC (.spT (.spC (.spT (.lf 14155443 15830143) (.lf 16622906 18557339)) (.spT (.lf 14141613 15808446) (.lf 16606665 18532977))) (.lf 26374456 29468579)) (.spT (.spC (.spT (.lf 14120921 15784497) (.lf 16582366 18505041)) (.spT (.lf 14107118 15754737) (.lf 16566157 18472622))) (.lf 26322994 29394991)))) (.spC (.spC (.spT (.spC (.spT (.lf 14083709 15733619) (.lf 16538668 18446994)) (.spT (.lf 14063149 15713436) (.lf 16514524 18422850))) (.lf 26271330 29331707)) (.spT (.spC (.spT (.lf 14056255 15693867) (.lf 16506428 18401953)) (.spT (.lf 14035725 15665678) (.lf 16482320 18369808))) (.lf 26232885 29281956))) (.spC (.spT (.spC (.spT (.lf 14017685 15579708) (.lf 16461135 18344664)) (.spT (.lf 14003956 15614409) (.lf 16445012 18312419))) (.spC (.lf 26265117 29302631) (.lf 26265117 29302631))) (.spT (.spC (.spT (.lf 13977913 15580728) (.lf 16414430 18273721)) (.spT (.lf 13964342 15503350) (.lf 16398493 18257784))) (.lf 26143402 29232068))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13954039 15490676) (.lf 16386394 18243078)) (.spT (.lf 13933618 15526646) (.lf 16362414 18211104))) (.spC (.lf 26176032 29180108) (.lf 26176032 29180108))) (.spT (.spC (.spT (.lf 13920025 15509350) (.lf 16346451 18191190)) (.spT (.lf 13899634 15481352) (.lf 16322506 18159263))) (.spC (.lf 26137726 29120196) (.lf 26137726 29120196)))) (.spC (.spT (.spC (.spT (.lf 13886050 15458478) (.lf 16306554 18133772)) (.spT (.lf 13872476 15437183) (.lf 16290614 18109862))) (.spC (.lf 26099420 29070672) (.lf 26099420 29070672))) (.spT (.spC (.spT (.lf 13852182 15415985) (.lf 16266782 18084754)) (.spT (.lf 13845408 15393427) (.lf 19975318 19975318))) (.spC (.lf 26048494 29008268) (.lf 26048494 29008268))))) (.spC (.spC (.spT (.spC (.spT (.lf 13825100 15377475) (.lf 19954627 19954627)) (.spT (.lf 13684861 15229541) (.lf 19934090 19934090))) (.spC (.lf 26010287 28948518) (.lf 26010287 28948518))) (.spT (.spC (.spT (.lf 13662039 15206576) (.lf 19913704 19913704)) (.spT (.lf 13648723 15193507) (.lf 19893470 19893470))) (.spC (.spT (.lf 25170411 25170411) (.lf 26029212 28945963)) (.spT (.lf 25151544 25151544) (.lf 26029212 28920519))))) (.spC (.spT (.spC (.spT (.lf 13635407 15162227) (.lf 19873384 19873384)) (.spT (.lf 13622117 15149184) (.lf 19853447 19853447))) (.spC (.spT (.lf 25132841 25132841) (.lf 26003867 28906816)) (.spT (.lf 25114301 25114301) (.lf 25991170 28881422)))) (.spT (.spC (.spT (.lf 13671818 15131837) (.lf 19833658 19833658)) (.spT (.lf 13651811 15167334) (.lf 19814014 19814014))) (.spC (.spT (.lf 25095923 25095923) (.lf 25978472 28860299)) (.spT (.lf 25077705 25077705) (.lf 25978472 28847614)))))))) = true) :=
  ⟨c4_B2b_sub_82, c4_B2b_sub_83⟩

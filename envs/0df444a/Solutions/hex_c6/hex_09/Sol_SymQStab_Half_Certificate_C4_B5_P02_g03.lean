-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:51:32.350071+00:00
-- url     : https://prove2.me/submissions/a193de57-9b7f-4fac-928f-73658c4f085a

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_56_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40406500 40406500) (.lf 38183768 50732827)) (.spT (.lf 40277624 40277624) (.lf 38109263 50546565))) (.spC (.spT (.lf 40152035 40152035) (.lf 38016223 50360593)) (.spT (.lf 40029637 40029637) (.lf 37923546 50175239)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_56_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39910339 39910339) (.lf 37849474 50026807)) (.spT (.lf 39794051 39794051) (.lf 37775622 49842175))) (.spC (.spT (.lf 39680689 39680689) (.lf 37701913 49694830)) (.spT (.lf 39570170 39570170) (.lf 37628348 49547700)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_56_p2 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39462415 39462415) (.lf 37555989 49384159)) (.spT (.lf 39357348 39357348) (.lf 37482709 49237599))) (.spC (.spT (.lf 39254897 39254897) (.lf 37409571 49091324)) (.spT (.lf 39154991 39154991) (.lf 37354826 48945336)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_56_p3 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39057562 39057562) (.lf 37282080 48799861)) (.spT (.lf 38962545 38962545) (.lf 37227520 48672556))) (.spC (.spT (.lf 38869876 38869876) (.lf 37173015 48527278)) (.spT (.lf 38779494 38779494) (.lf 37100482 48400346)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_56_p4 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38691342 38691342) (.lf 37048315 48278092)) (.spT (.lf 38605362 38605362) (.lf 36994098 48151585))) (.spC (.spT (.lf 38521499 38521499) (.lf 36939881 48025114)) (.spT (.lf 38439702 38439702) (.lf 36885823 47898978)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_56_p5 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38359918 38359918) (.lf 36832045 47791387)) (.spT (.lf 38282099 38282099) (.lf 36796076 47665496))) (.spC (.spT (.lf 38206196 38206196) (.lf 36742281 47557905)) (.spT (.lf 38132164 38132164) (.lf 36706417 47450314)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_56_p6 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38059959 38059959) (.lf 36652480 47342544)) (.spT (.lf 37989537 37989537) (.lf 36616687 47235164))) (.spC (.spT (.lf 37920856 37920856) (.lf 36580998 47128097)) (.spT (.lf 37853876 37853876) (.lf 36545309 47038876)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_56_p7 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37788558 37788558) (.lf 36491811 46931913)) (.spT (.lf 37724864 37724864) (.lf 36456192 46842865))) (.spC (.spT (.lf 37662758 37662758) (.lf 36438382 46753887)) (.spT (.lf 37602204 37602204) (.lf 36402832 46665013)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_56 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40406500 40406500) (.lf 38183768 50732827)) (.spT (.lf 40277624 40277624) (.lf 38109263 50546565))) (.spC (.spT (.lf 40152035 40152035) (.lf 38016223 50360593)) (.spT (.lf 40029637 40029637) (.lf 37923546 50175239)))) (.spC (.spC (.spT (.lf 39910339 39910339) (.lf 37849474 50026807)) (.spT (.lf 39794051 39794051) (.lf 37775622 49842175))) (.spC (.spT (.lf 39680689 39680689) (.lf 37701913 49694830)) (.spT (.lf 39570170 39570170) (.lf 37628348 49547700))))) (.spC (.spC (.spC (.spT (.lf 39462415 39462415) (.lf 37555989 49384159)) (.spT (.lf 39357348 39357348) (.lf 37482709 49237599))) (.spC (.spT (.lf 39254897 39254897) (.lf 37409571 49091324)) (.spT (.lf 39154991 39154991) (.lf 37354826 48945336)))) (.spC (.spC (.spT (.lf 39057562 39057562) (.lf 37282080 48799861)) (.spT (.lf 38962545 38962545) (.lf 37227520 48672556))) (.spC (.spT (.lf 38869876 38869876) (.lf 37173015 48527278)) (.spT (.lf 38779494 38779494) (.lf 37100482 48400346)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38691342 38691342) (.lf 37048315 48278092)) (.spT (.lf 38605362 38605362) (.lf 36994098 48151585))) (.spC (.spT (.lf 38521499 38521499) (.lf 36939881 48025114)) (.spT (.lf 38439702 38439702) (.lf 36885823 47898978)))) (.spC (.spC (.spT (.lf 38359918 38359918) (.lf 36832045 47791387)) (.spT (.lf 38282099 38282099) (.lf 36796076 47665496))) (.spC (.spT (.lf 38206196 38206196) (.lf 36742281 47557905)) (.spT (.lf 38132164 38132164) (.lf 36706417 47450314))))) (.spC (.spC (.spC (.spT (.lf 38059959 38059959) (.lf 36652480 47342544)) (.spT (.lf 37989537 37989537) (.lf 36616687 47235164))) (.spC (.spT (.lf 37920856 37920856) (.lf 36580998 47128097)) (.spT (.lf 37853876 37853876) (.lf 36545309 47038876)))) (.spC (.spC (.spT (.lf 37788558 37788558) (.lf 36491811 46931913)) (.spT (.lf 37724864 37724864) (.lf 36456192 46842865))) (.spC (.spT (.lf 37662758 37662758) (.lf 36438382 46753887)) (.spT (.lf 37602204 37602204) (.lf 36402832 46665013))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B5_sub_56_p0 c4_B5_sub_56_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B5_sub_56_p2 c4_B5_sub_56_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B5_sub_56_p4 c4_B5_sub_56_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B5_sub_56_p6 c4_B5_sub_56_p7)))

private theorem c4_B5_sub_57_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66083817 87002603) (.lf 76549580 100757605)) (.spT (.lf 64893230 85487520) (.lf 75512122 99646043))) (.spC (.spT (.lf 64198615 84901465) (.lf 74703843 98908435)) (.spT (.lf 63265496 83802080) (.lf 73618032 97605461)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_57_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 62680744 83259874) (.lf 72772201 96762528)) (.spT (.lf 61871370 82416311) (.lf 71995776 95915519))) (.spC (.spT (.lf 61146058 81520599) (.lf 71151776 95000525)) (.spT (.lf 60552407 81029757) (.lf 70460982 94378811)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_57_p2 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60127932 80765383) (.lf 69808393 93718112)) (.spT (.lf 59409145 79808324) (.lf 69130641 93040361))) (.spC (.spT (.lf 58830766 79130411) (.lf 68457619 92233627)) (.spT (.lf 58430167 78686891) (.lf 67991467 91700883)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_57_p3 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58153288 78093062) (.lf 67669281 91045386)) (.spT (.lf 57794919 77484014) (.lf 67405463 90385841))) (.spC (.spT (.lf 57569595 77008475) (.lf 67142672 89860002)) (.spT (.lf 57419541 76416692) (.lf 66815466 89205590)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_57_p4 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57231876 75914260) (.lf 66597092 88661360)) (.spT (.lf 56805147 75432257) (.lf 66402364 88142084))) (.spC (.spT (.lf 56638563 75015543) (.lf 66207636 87688098)) (.spT (.lf 56472954 74600888) (.lf 66014046 87236389)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_57_p5 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56307930 74187153) (.lf 65821141 86785731)) (.spT (.lf 56198060 73826441) (.lf 65692710 86400437))) (.spC (.spT (.lf 56088459 73466983) (.lf 65564591 86016455)) (.spT (.lf 55951791 73082191) (.lf 65404833 85601085)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_57_p6 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55843217 73010073) (.lf 65277915 85249682)) (.spT (.lf 55761455 72709409) (.lf 65182340 84931098))) (.spC (.spT (.lf 55652599 72414808) (.lf 65055093 84612638)) (.spT (.lf 55598251 72109069) (.lf 64991562 84294986)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_57_p7 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55490189 71816708) (.lf 64865243 83978941)) (.spT (.lf 55463094 71569267) (.lf 64833571 83725561))) (.spC (.spT (.lf 55408957 71328000) (.lf 64770288 83472428)) (.spT (.lf 55354873 71086968) (.lf 64707066 83219543)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_57 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 66083817 87002603) (.lf 76549580 100757605)) (.spT (.lf 64893230 85487520) (.lf 75512122 99646043))) (.spC (.spT (.lf 64198615 84901465) (.lf 74703843 98908435)) (.spT (.lf 63265496 83802080) (.lf 73618032 97605461)))) (.spC (.spC (.spT (.lf 62680744 83259874) (.lf 72772201 96762528)) (.spT (.lf 61871370 82416311) (.lf 71995776 95915519))) (.spC (.spT (.lf 61146058 81520599) (.lf 71151776 95000525)) (.spT (.lf 60552407 81029757) (.lf 70460982 94378811))))) (.spC (.spC (.spC (.spT (.lf 60127932 80765383) (.lf 69808393 93718112)) (.spT (.lf 59409145 79808324) (.lf 69130641 93040361))) (.spC (.spT (.lf 58830766 79130411) (.lf 68457619 92233627)) (.spT (.lf 58430167 78686891) (.lf 67991467 91700883)))) (.spC (.spC (.spT (.lf 58153288 78093062) (.lf 67669281 91045386)) (.spT (.lf 57794919 77484014) (.lf 67405463 90385841))) (.spC (.spT (.lf 57569595 77008475) (.lf 67142672 89860002)) (.spT (.lf 57419541 76416692) (.lf 66815466 89205590)))))) (.spC (.spC (.spC (.spC (.spT (.lf 57231876 75914260) (.lf 66597092 88661360)) (.spT (.lf 56805147 75432257) (.lf 66402364 88142084))) (.spC (.spT (.lf 56638563 75015543) (.lf 66207636 87688098)) (.spT (.lf 56472954 74600888) (.lf 66014046 87236389)))) (.spC (.spC (.spT (.lf 56307930 74187153) (.lf 65821141 86785731)) (.spT (.lf 56198060 73826441) (.lf 65692710 86400437))) (.spC (.spT (.lf 56088459 73466983) (.lf 65564591 86016455)) (.spT (.lf 55951791 73082191) (.lf 65404833 85601085))))) (.spC (.spC (.spC (.spT (.lf 55843217 73010073) (.lf 65277915 85249682)) (.spT (.lf 55761455 72709409) (.lf 65182340 84931098))) (.spC (.spT (.lf 55652599 72414808) (.lf 65055093 84612638)) (.spT (.lf 55598251 72109069) (.lf 64991562 84294986)))) (.spC (.spC (.spT (.lf 55490189 71816708) (.lf 64865243 83978941)) (.spT (.lf 55463094 71569267) (.lf 64833571 83725561))) (.spC (.spT (.lf 55408957 71328000) (.lf 64770288 83472428)) (.spT (.lf 55354873 71086968) (.lf 64707066 83219543))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B5_sub_57_p0 c4_B5_sub_57_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B5_sub_57_p2 c4_B5_sub_57_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B5_sub_57_p4 c4_B5_sub_57_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B5_sub_57_p6 c4_B5_sub_57_p7)))

private theorem c4_B5_sub_58_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 118327131 156794806) (.lf 138952961 183934057)) (.spT (.lf 115061009 152618813) (.lf 135740176 180721271))) (.spC (.spT (.lf 112397439 150116225) (.lf 132597901 177050174)) (.spT (.lf 110227604 147568419) (.lf 130038096 174490369)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_58_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108859896 146946205) (.lf 127835474 172413428)) (.spT (.lf 106680530 144131997) (.lf 125853529 170679226))) (.spC (.spT (.lf 105450712 142491336) (.lf 124402683 168246579)) (.spT (.lf 104834641 140703691) (.lf 123675890 166308465)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_58_p2 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 103870823 139148189) (.lf 123106161 164635011)) (.spT (.lf 103843170 138191109) (.lf 122506228 163075187))) (.spC (.spT (.lf 103541208 136477652) (.lf 122149996 161766518)) (.spT (.lf 103137539 135622877) (.lf 121673778 160337863)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_58_p3 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102936586 134602078) (.lf 121436709 159268910)) (.spT (.lf 102735734 133702410) (.lf 121199760 158321111))) (.spC (.spT (.lf 102398821 132779370) (.lf 121081285 157374006)) (.spT (.lf 102298920 132271788) (.lf 120963157 156606173)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_58 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 118327131 156794806) (.lf 138952961 183934057)) (.spT (.lf 115061009 152618813) (.lf 135740176 180721271))) (.spC (.spT (.lf 112397439 150116225) (.lf 132597901 177050174)) (.spT (.lf 110227604 147568419) (.lf 130038096 174490369)))) (.spC (.spC (.spT (.lf 108859896 146946205) (.lf 127835474 172413428)) (.spT (.lf 106680530 144131997) (.lf 125853529 170679226))) (.spC (.spT (.lf 105450712 142491336) (.lf 124402683 168246579)) (.spT (.lf 104834641 140703691) (.lf 123675890 166308465))))) (.spC (.spC (.spC (.spT (.lf 103870823 139148189) (.lf 123106161 164635011)) (.spT (.lf 103843170 138191109) (.lf 122506228 163075187))) (.spC (.spT (.lf 103541208 136477652) (.lf 122149996 161766518)) (.spT (.lf 103137539 135622877) (.lf 121673778 160337863)))) (.spC (.spC (.spT (.lf 102936586 134602078) (.lf 121436709 159268910)) (.spT (.lf 102735734 133702410) (.lf 121199760 158321111))) (.spC (.spT (.lf 102398821 132779370) (.lf 121081285 157374006)) (.spT (.lf 102298920 132271788) (.lf 120963157 156606173)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B5_sub_58_p0 c4_B5_sub_58_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B5_sub_58_p2 c4_B5_sub_58_p3))

private theorem c4_B5_sub_59_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 220076923 294075021) (.lf 220076923 294075021)) (.lf 260831908 349094252)) (.spT (.spC (.lf 209717067 281801859) (.lf 209717067 281801859)) (.lf 250876492 338641064))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_59_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 204190050 277532447) (.lf 204190050 277532447)) (.lf 242003023 329525284)) (.spT (.lf 199276912 270644954) (.lf 236180043 322770628))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_59_p2 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 197184529 265180040) (.lf 234242410 316420567)) (.spT (.lf 196488481 261375808) (.lf 232875236 311407597))) (.spC (.spT (.lf 195198867 257621510) (.lf 232422836 307556104)) (.spT (.lf 195008429 255402687) (.lf 232196082 304381548)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_59 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 220076923 294075021) (.lf 220076923 294075021)) (.lf 260831908 349094252)) (.spT (.spC (.lf 209717067 281801859) (.lf 209717067 281801859)) (.lf 250876492 338641064))) (.spC (.spT (.spC (.lf 204190050 277532447) (.lf 204190050 277532447)) (.lf 242003023 329525284)) (.spT (.lf 199276912 270644954) (.lf 236180043 322770628)))) (.spC (.spC (.spT (.lf 197184529 265180040) (.lf 234242410 316420567)) (.spT (.lf 196488481 261375808) (.lf 232875236 311407597))) (.spC (.spT (.lf 195198867 257621510) (.lf 232422836 307556104)) (.spT (.lf 195008429 255402687) (.lf 232196082 304381548))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B5_sub_59_p0 c4_B5_sub_59_p1) c4_B5_sub_59_p2)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40406500 40406500) (.lf 38183768 50732827)) (.spT (.lf 40277624 40277624) (.lf 38109263 50546565))) (.spC (.spT (.lf 40152035 40152035) (.lf 38016223 50360593)) (.spT (.lf 40029637 40029637) (.lf 37923546 50175239)))) (.spC (.spC (.spT (.lf 39910339 39910339) (.lf 37849474 50026807)) (.spT (.lf 39794051 39794051) (.lf 37775622 49842175))) (.spC (.spT (.lf 39680689 39680689) (.lf 37701913 49694830)) (.spT (.lf 39570170 39570170) (.lf 37628348 49547700))))) (.spC (.spC (.spC (.spT (.lf 39462415 39462415) (.lf 37555989 49384159)) (.spT (.lf 39357348 39357348) (.lf 37482709 49237599))) (.spC (.spT (.lf 39254897 39254897) (.lf 37409571 49091324)) (.spT (.lf 39154991 39154991) (.lf 37354826 48945336)))) (.spC (.spC (.spT (.lf 39057562 39057562) (.lf 37282080 48799861)) (.spT (.lf 38962545 38962545) (.lf 37227520 48672556))) (.spC (.spT (.lf 38869876 38869876) (.lf 37173015 48527278)) (.spT (.lf 38779494 38779494) (.lf 37100482 48400346)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38691342 38691342) (.lf 37048315 48278092)) (.spT (.lf 38605362 38605362) (.lf 36994098 48151585))) (.spC (.spT (.lf 38521499 38521499) (.lf 36939881 48025114)) (.spT (.lf 38439702 38439702) (.lf 36885823 47898978)))) (.spC (.spC (.spT (.lf 38359918 38359918) (.lf 36832045 47791387)) (.spT (.lf 38282099 38282099) (.lf 36796076 47665496))) (.spC (.spT (.lf 38206196 38206196) (.lf 36742281 47557905)) (.spT (.lf 38132164 38132164) (.lf 36706417 47450314))))) (.spC (.spC (.spC (.spT (.lf 38059959 38059959) (.lf 36652480 47342544)) (.spT (.lf 37989537 37989537) (.lf 36616687 47235164))) (.spC (.spT (.lf 37920856 37920856) (.lf 36580998 47128097)) (.spT (.lf 37853876 37853876) (.lf 36545309 47038876)))) (.spC (.spC (.spT (.lf 37788558 37788558) (.lf 36491811 46931913)) (.spT (.lf 37724864 37724864) (.lf 36456192 46842865))) (.spC (.spT (.lf 37662758 37662758) (.lf 36438382 46753887)) (.spT (.lf 37602204 37602204) (.lf 36402832 46665013))))))) = true) ∧
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 66083817 87002603) (.lf 76549580 100757605)) (.spT (.lf 64893230 85487520) (.lf 75512122 99646043))) (.spC (.spT (.lf 64198615 84901465) (.lf 74703843 98908435)) (.spT (.lf 63265496 83802080) (.lf 73618032 97605461)))) (.spC (.spC (.spT (.lf 62680744 83259874) (.lf 72772201 96762528)) (.spT (.lf 61871370 82416311) (.lf 71995776 95915519))) (.spC (.spT (.lf 61146058 81520599) (.lf 71151776 95000525)) (.spT (.lf 60552407 81029757) (.lf 70460982 94378811))))) (.spC (.spC (.spC (.spT (.lf 60127932 80765383) (.lf 69808393 93718112)) (.spT (.lf 59409145 79808324) (.lf 69130641 93040361))) (.spC (.spT (.lf 58830766 79130411) (.lf 68457619 92233627)) (.spT (.lf 58430167 78686891) (.lf 67991467 91700883)))) (.spC (.spC (.spT (.lf 58153288 78093062) (.lf 67669281 91045386)) (.spT (.lf 57794919 77484014) (.lf 67405463 90385841))) (.spC (.spT (.lf 57569595 77008475) (.lf 67142672 89860002)) (.spT (.lf 57419541 76416692) (.lf 66815466 89205590)))))) (.spC (.spC (.spC (.spC (.spT (.lf 57231876 75914260) (.lf 66597092 88661360)) (.spT (.lf 56805147 75432257) (.lf 66402364 88142084))) (.spC (.spT (.lf 56638563 75015543) (.lf 66207636 87688098)) (.spT (.lf 56472954 74600888) (.lf 66014046 87236389)))) (.spC (.spC (.spT (.lf 56307930 74187153) (.lf 65821141 86785731)) (.spT (.lf 56198060 73826441) (.lf 65692710 86400437))) (.spC (.spT (.lf 56088459 73466983) (.lf 65564591 86016455)) (.spT (.lf 55951791 73082191) (.lf 65404833 85601085))))) (.spC (.spC (.spC (.spT (.lf 55843217 73010073) (.lf 65277915 85249682)) (.spT (.lf 55761455 72709409) (.lf 65182340 84931098))) (.spC (.spT (.lf 55652599 72414808) (.lf 65055093 84612638)) (.spT (.lf 55598251 72109069) (.lf 64991562 84294986)))) (.spC (.spC (.spT (.lf 55490189 71816708) (.lf 64865243 83978941)) (.spT (.lf 55463094 71569267) (.lf 64833571 83725561))) (.spC (.spT (.lf 55408957 71328000) (.lf 64770288 83472428)) (.spT (.lf 55354873 71086968) (.lf 64707066 83219543))))))) = true) ∧
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 118327131 156794806) (.lf 138952961 183934057)) (.spT (.lf 115061009 152618813) (.lf 135740176 180721271))) (.spC (.spT (.lf 112397439 150116225) (.lf 132597901 177050174)) (.spT (.lf 110227604 147568419) (.lf 130038096 174490369)))) (.spC (.spC (.spT (.lf 108859896 146946205) (.lf 127835474 172413428)) (.spT (.lf 106680530 144131997) (.lf 125853529 170679226))) (.spC (.spT (.lf 105450712 142491336) (.lf 124402683 168246579)) (.spT (.lf 104834641 140703691) (.lf 123675890 166308465))))) (.spC (.spC (.spC (.spT (.lf 103870823 139148189) (.lf 123106161 164635011)) (.spT (.lf 103843170 138191109) (.lf 122506228 163075187))) (.spC (.spT (.lf 103541208 136477652) (.lf 122149996 161766518)) (.spT (.lf 103137539 135622877) (.lf 121673778 160337863)))) (.spC (.spC (.spT (.lf 102936586 134602078) (.lf 121436709 159268910)) (.spT (.lf 102735734 133702410) (.lf 121199760 158321111))) (.spC (.spT (.lf 102398821 132779370) (.lf 121081285 157374006)) (.spT (.lf 102298920 132271788) (.lf 120963157 156606173)))))) = true) ∧
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 220076923 294075021) (.lf 220076923 294075021)) (.lf 260831908 349094252)) (.spT (.spC (.lf 209717067 281801859) (.lf 209717067 281801859)) (.lf 250876492 338641064))) (.spC (.spT (.spC (.lf 204190050 277532447) (.lf 204190050 277532447)) (.lf 242003023 329525284)) (.spT (.lf 199276912 270644954) (.lf 236180043 322770628)))) (.spC (.spC (.spT (.lf 197184529 265180040) (.lf 234242410 316420567)) (.spT (.lf 196488481 261375808) (.lf 232875236 311407597))) (.spC (.spT (.lf 195198867 257621510) (.lf 232422836 307556104)) (.spT (.lf 195008429 255402687) (.lf 232196082 304381548))))) = true) :=
  ⟨c4_B5_sub_56, c4_B5_sub_57, c4_B5_sub_58, c4_B5_sub_59⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:19:01.460033+00:00
-- url     : https://prove2.me/submissions/1eb64940-c818-40ac-9df0-3ee54e8859fb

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_67_p0 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42814403 42814403) (.lf 39925095 51675555)) (.spT (.lf 42767962 42767962) (.lf 39925095 51617071))) (.spC (.spT (.lf 42722604 42722604) (.lf 39905600 51539131)) (.spT (.lf 42678311 42678311) (.lf 39886124 51461228)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_67_p1 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42635064 42635064) (.lf 39866668 51402868)) (.spT (.lf 42592847 42592847) (.lf 39847202 51325003))) (.spC (.spT (.lf 42551642 42551642) (.lf 39847211 51266652)) (.spT (.lf 42511433 42511433) (.lf 39827754 51188825)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_67_p2 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42472205 42472205) (.lf 39827678 51129990)) (.spT (.lf 42433940 42433940) (.lf 39808231 51071648))) (.spC (.spT (.lf 42396625 42396625) (.lf 39808241 50993907)) (.spT (.lf 42360243 42360243) (.lf 39788803 50935594)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_67_p3 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42324781 42324781) (.lf 39788813 50877357)) (.spT (.lf 42290223 42290223) (.lf 39788813 50819073))) (.spC (.spT (.lf 34953561 44624497) (.lf 39769385 50760789)) (.spT (.lf 34953561 44566213) (.lf 39769385 50702504)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_67_p4 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34953677 44508277) (.lf 39769517 50644589)) (.spT (.lf 34953677 44469439) (.lf 39769517 50605752))) (.spC (.spT (.lf 34953677 44411231) (.lf 39769517 50547543)) (.spT (.lf 34953677 44352974) (.lf 39769517 50489287)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_67_p5 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34953677 44314175) (.lf 39769517 50450487)) (.spT (.lf 34936618 44258942) (.lf 39750108 50392259))) (.spC (.spT (.lf 34936618 44200714) (.lf 39750108 50334032)) (.spT (.lf 34936618 44161896) (.lf 39750108 50295213)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_67_p6 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34876002 44119703) (.lf 39769517 50256015)) (.spT (.lf 34936618 44064470) (.lf 39750108 50197788))) (.spC (.spT (.lf 34876002 44022666) (.lf 39769517 50158979)) (.spT (.lf 34876002 43983829) (.lf 39769517 50120141)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_67_p7 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34875969 43925655) (.lf 39769479 50061961)) (.spT (.lf 34875969 43886836) (.lf 39769479 50023142))) (.spC (.spT (.lf 34875986 43847948) (.lf 39769498 49984258)) (.spT (.lf 34893015 43806115) (.lf 39788917 49945420)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_67 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42814403 42814403) (.lf 39925095 51675555)) (.spT (.lf 42767962 42767962) (.lf 39925095 51617071))) (.spC (.spT (.lf 42722604 42722604) (.lf 39905600 51539131)) (.spT (.lf 42678311 42678311) (.lf 39886124 51461228)))) (.spC (.spC (.spT (.lf 42635064 42635064) (.lf 39866668 51402868)) (.spT (.lf 42592847 42592847) (.lf 39847202 51325003))) (.spC (.spT (.lf 42551642 42551642) (.lf 39847211 51266652)) (.spT (.lf 42511433 42511433) (.lf 39827754 51188825))))) (.spC (.spC (.spC (.spT (.lf 42472205 42472205) (.lf 39827678 51129990)) (.spT (.lf 42433940 42433940) (.lf 39808231 51071648))) (.spC (.spT (.lf 42396625 42396625) (.lf 39808241 50993907)) (.spT (.lf 42360243 42360243) (.lf 39788803 50935594)))) (.spC (.spC (.spT (.lf 42324781 42324781) (.lf 39788813 50877357)) (.spT (.lf 42290223 42290223) (.lf 39788813 50819073))) (.spC (.spT (.lf 34953561 44624497) (.lf 39769385 50760789)) (.spT (.lf 34953561 44566213) (.lf 39769385 50702504)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34953677 44508277) (.lf 39769517 50644589)) (.spT (.lf 34953677 44469439) (.lf 39769517 50605752))) (.spC (.spT (.lf 34953677 44411231) (.lf 39769517 50547543)) (.spT (.lf 34953677 44352974) (.lf 39769517 50489287)))) (.spC (.spC (.spT (.lf 34953677 44314175) (.lf 39769517 50450487)) (.spT (.lf 34936618 44258942) (.lf 39750108 50392259))) (.spC (.spT (.lf 34936618 44200714) (.lf 39750108 50334032)) (.spT (.lf 34936618 44161896) (.lf 39750108 50295213))))) (.spC (.spC (.spC (.spT (.lf 34876002 44119703) (.lf 39769517 50256015)) (.spT (.lf 34936618 44064470) (.lf 39750108 50197788))) (.spC (.spT (.lf 34876002 44022666) (.lf 39769517 50158979)) (.spT (.lf 34876002 43983829) (.lf 39769517 50120141)))) (.spC (.spC (.spT (.lf 34875969 43925655) (.lf 39769479 50061961)) (.spT (.lf 34875969 43886836) (.lf 39769479 50023142))) (.spC (.spT (.lf 34875986 43847948) (.lf 39769498 49984258)) (.spT (.lf 34893015 43806115) (.lf 39788917 49945420))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B6_sub_67_p0 c4_B6_sub_67_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B6_sub_67_p2 c4_B6_sub_67_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B6_sub_67_p4 c4_B6_sub_67_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B6_sub_67_p6 c4_B6_sub_67_p7)))

private theorem c4_B6_sub_68_p0 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59448066 79884099) (.lf 68707471 92364167)) (.spT (.lf 59524074 79661315) (.lf 68640374 91995133))) (.spC (.spT (.lf 59303184 79244393) (.lf 68540022 91694046)) (.spT (.lf 59140439 78815613) (.lf 68506572 91392991)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_68_p1 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59082797 78560887) (.lf 68439801 91126007)) (.spT (.lf 59053948 78299679) (.lf 68406384 90858664))) (.spC (.spT (.lf 58996335 78278465) (.lf 68339646 90558245)) (.spT (.lf 58967528 78050878) (.lf 68306277 90324662)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_68_p2 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58967640 77818199) (.lf 68306407 90092006)) (.spT (.lf 58938862 77590834) (.lf 68273070 89858651))) (.spC (.spT (.lf 58910083 77363420) (.lf 68239734 89625247)) (.spT (.lf 58910083 77163499) (.lf 68239734 89425326)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_68_p3 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58910097 76963689) (.lf 68239750 89225519)) (.spT (.lf 58910097 76763768) (.lf 68239750 89025598))) (.spC (.spT (.lf 58910083 76597218) (.lf 68239734 88859045)) (.spT (.lf 58938862 76424546) (.lf 68273070 88692363)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_68_p4 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58938286 76260795) (.lf 68272404 88528492)) (.spT (.lf 58967065 76088124) (.lf 68305740 88361812))) (.spC (.spT (.lf 58728950 75948550) (.lf 68339142 88228239)) (.spT (.lf 58728950 75781706) (.lf 68339142 88061395)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_68_p5 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58757598 75642045) (.lf 68372478 87927725)) (.spT (.lf 58815007 75496436) (.lf 68439280 87794120))) (.spC (.spT (.lf 58843753 75390091) (.lf 68472731 87693785)) (.spT (.lf 58872499 75250279) (.lf 68506181 87559984)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_68_p6 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58929571 75138173) (.lf 68572592 87459811)) (.spT (.lf 58987148 75025637) (.lf 68639590 87359314))) (.spC (.spT (.lf 59015936 74918957) (.lf 68673089 87258653)) (.spT (.lf 59073625 74806201) (.lf 68740219 87157959)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_68_p7 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59131385 74726831) (.lf 68807430 87090666)) (.spT (.lf 59189159 74647523) (.lf 68874657 87023438))) (.spC (.spT (.lf 59246932 74534503) (.lf 68941885 86922498)) (.spT (.lf 59333805 74482643) (.lf 69042973 86888802)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_68 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 59448066 79884099) (.lf 68707471 92364167)) (.spT (.lf 59524074 79661315) (.lf 68640374 91995133))) (.spC (.spT (.lf 59303184 79244393) (.lf 68540022 91694046)) (.spT (.lf 59140439 78815613) (.lf 68506572 91392991)))) (.spC (.spC (.spT (.lf 59082797 78560887) (.lf 68439801 91126007)) (.spT (.lf 59053948 78299679) (.lf 68406384 90858664))) (.spC (.spT (.lf 58996335 78278465) (.lf 68339646 90558245)) (.spT (.lf 58967528 78050878) (.lf 68306277 90324662))))) (.spC (.spC (.spC (.spT (.lf 58967640 77818199) (.lf 68306407 90092006)) (.spT (.lf 58938862 77590834) (.lf 68273070 89858651))) (.spC (.spT (.lf 58910083 77363420) (.lf 68239734 89625247)) (.spT (.lf 58910083 77163499) (.lf 68239734 89425326)))) (.spC (.spC (.spT (.lf 58910097 76963689) (.lf 68239750 89225519)) (.spT (.lf 58910097 76763768) (.lf 68239750 89025598))) (.spC (.spT (.lf 58910083 76597218) (.lf 68239734 88859045)) (.spT (.lf 58938862 76424546) (.lf 68273070 88692363)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58938286 76260795) (.lf 68272404 88528492)) (.spT (.lf 58967065 76088124) (.lf 68305740 88361812))) (.spC (.spT (.lf 58728950 75948550) (.lf 68339142 88228239)) (.spT (.lf 58728950 75781706) (.lf 68339142 88061395)))) (.spC (.spC (.spT (.lf 58757598 75642045) (.lf 68372478 87927725)) (.spT (.lf 58815007 75496436) (.lf 68439280 87794120))) (.spC (.spT (.lf 58843753 75390091) (.lf 68472731 87693785)) (.spT (.lf 58872499 75250279) (.lf 68506181 87559984))))) (.spC (.spC (.spC (.spT (.lf 58929571 75138173) (.lf 68572592 87459811)) (.spT (.lf 58987148 75025637) (.lf 68639590 87359314))) (.spC (.spT (.lf 59015936 74918957) (.lf 68673089 87258653)) (.spT (.lf 59073625 74806201) (.lf 68740219 87157959)))) (.spC (.spC (.spT (.lf 59131385 74726831) (.lf 68807430 87090666)) (.spT (.lf 59189159 74647523) (.lf 68874657 87023438))) (.spC (.spT (.lf 59246932 74534503) (.lf 68941885 86922498)) (.spT (.lf 59333805 74482643) (.lf 69042973 86888802))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B6_sub_68_p0 c4_B6_sub_68_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B6_sub_68_p2 c4_B6_sub_68_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B6_sub_68_p4 c4_B6_sub_68_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B6_sub_68_p6 c4_B6_sub_68_p7)))

private theorem c4_B6_sub_69_p0 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 105504212 141947823) (.lf 123894855 167113965)) (.spT (.lf 105504212 141584850) (.lf 123894855 166267028))) (.spC (.spT (.lf 105504212 140798408) (.lf 123894855 165480586)) (.spT (.lf 105555728 139576209) (.lf 123955350 164754639)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_69_p1 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 105607043 138960904) (.lf 124015610 164151574)) (.spT (.lf 105710275 139299962) (.lf 124136837 163545438))) (.spC (.spT (.lf 105865023 138294414) (.lf 124318560 163061002)) (.spT (.lf 106020175 137832992) (.lf 124500756 162635877)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_69_p2 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 105787037 137405956) (.lf 124799453 162268347)) (.spT (.lf 106430286 137491929) (.lf 124982354 161902545))) (.spC (.spT (.lf 106742297 137114935) (.lf 125348753 161597114)) (.spT (.lf 106950982 136822011) (.lf 125593814 161352052)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_69_p3 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 107317008 136552576) (.lf 126023643 161166569)) (.spT (.lf 107579269 136307639) (.lf 126331619 160981783))) (.spC (.spT (.lf 107452597 136099296) (.lf 126764354 160857959)) (.spT (.lf 107767861 135902680) (.lf 127136279 160733984)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_69 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 105504212 141947823) (.lf 123894855 167113965)) (.spT (.lf 105504212 141584850) (.lf 123894855 166267028))) (.spC (.spT (.lf 105504212 140798408) (.lf 123894855 165480586)) (.spT (.lf 105555728 139576209) (.lf 123955350 164754639)))) (.spC (.spC (.spT (.lf 105607043 138960904) (.lf 124015610 164151574)) (.spT (.lf 105710275 139299962) (.lf 124136837 163545438))) (.spC (.spT (.lf 105865023 138294414) (.lf 124318560 163061002)) (.spT (.lf 106020175 137832992) (.lf 124500756 162635877))))) (.spC (.spC (.spC (.spT (.lf 105787037 137405956) (.lf 124799453 162268347)) (.spT (.lf 106430286 137491929) (.lf 124982354 161902545))) (.spC (.spT (.lf 106742297 137114935) (.lf 125348753 161597114)) (.spT (.lf 106950982 136822011) (.lf 125593814 161352052)))) (.spC (.spC (.spT (.lf 107317008 136552576) (.lf 126023643 161166569)) (.spT (.lf 107579269 136307639) (.lf 126331619 160981783))) (.spC (.spT (.lf 107452597 136099296) (.lf 126764354 160857959)) (.spT (.lf 107767861 135902680) (.lf 127136279 160733984)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B6_sub_69_p0 c4_B6_sub_69_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B6_sub_69_p2 c4_B6_sub_69_p3))

private theorem c4_B6_sub_70_p0 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 197007067 266669343) (.lf 233489858 316833180)) (.spT (.lf 197199457 264112163) (.lf 233717875 314324988))) (.spC (.spT (.lf 197970145 262777617) (.lf 234631283 312270154)) (.spT (.lf 198744222 261207962) (.lf 235548708 310894017)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_70_p1 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 199906205 260907424) (.lf 236925872 309958484)) (.spT (.lf 201080972 259690960) (.lf 238318189 309030272))) (.spC (.spT (.lf 202456919 259119011) (.lf 239948941 308795940)) (.spT (.lf 203572490 259438796) (.lf 241830893 308560696)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_70 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 197007067 266669343) (.lf 233489858 316833180)) (.spT (.lf 197199457 264112163) (.lf 233717875 314324988))) (.spC (.spT (.lf 197970145 262777617) (.lf 234631283 312270154)) (.spT (.lf 198744222 261207962) (.lf 235548708 310894017)))) (.spC (.spC (.spT (.lf 199906205 260907424) (.lf 236925872 309958484)) (.spT (.lf 201080972 259690960) (.lf 238318189 309030272))) (.spC (.spT (.lf 202456919 259119011) (.lf 239948941 308795940)) (.spT (.lf 203572490 259438796) (.lf 241830893 308560696))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B6_sub_70_p0 c4_B6_sub_70_p1)

theorem c4_B6_sub_71 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 377279350 515454273) (.lf 447145896 615014102)) (.spT (.lf 380103523 509651507) (.lf 451538292 608425508))) (.spC (.spT (.lf 384043410 506621145) (.lf 457279595 604864809)) (.spT (.lf 390085391 505540966) (.lf 464473768 603515901)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_72 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 723514745 1005583286) (.lf 723514745 1005583286)) (.lf 857498957 1203209998)) (.spT (.spC (.lf 743532939 993469100) (.lf 743532939 993469100)) (.lf 1012030945 1377283557))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_73 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1370049132 1948173051) (.lf 1370049132 1948173051)) (.spC (.lf 1805973856 2658107602) (.lf 1805973856 2658107602))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42814403 42814403) (.lf 39925095 51675555)) (.spT (.lf 42767962 42767962) (.lf 39925095 51617071))) (.spC (.spT (.lf 42722604 42722604) (.lf 39905600 51539131)) (.spT (.lf 42678311 42678311) (.lf 39886124 51461228)))) (.spC (.spC (.spT (.lf 42635064 42635064) (.lf 39866668 51402868)) (.spT (.lf 42592847 42592847) (.lf 39847202 51325003))) (.spC (.spT (.lf 42551642 42551642) (.lf 39847211 51266652)) (.spT (.lf 42511433 42511433) (.lf 39827754 51188825))))) (.spC (.spC (.spC (.spT (.lf 42472205 42472205) (.lf 39827678 51129990)) (.spT (.lf 42433940 42433940) (.lf 39808231 51071648))) (.spC (.spT (.lf 42396625 42396625) (.lf 39808241 50993907)) (.spT (.lf 42360243 42360243) (.lf 39788803 50935594)))) (.spC (.spC (.spT (.lf 42324781 42324781) (.lf 39788813 50877357)) (.spT (.lf 42290223 42290223) (.lf 39788813 50819073))) (.spC (.spT (.lf 34953561 44624497) (.lf 39769385 50760789)) (.spT (.lf 34953561 44566213) (.lf 39769385 50702504)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34953677 44508277) (.lf 39769517 50644589)) (.spT (.lf 34953677 44469439) (.lf 39769517 50605752))) (.spC (.spT (.lf 34953677 44411231) (.lf 39769517 50547543)) (.spT (.lf 34953677 44352974) (.lf 39769517 50489287)))) (.spC (.spC (.spT (.lf 34953677 44314175) (.lf 39769517 50450487)) (.spT (.lf 34936618 44258942) (.lf 39750108 50392259))) (.spC (.spT (.lf 34936618 44200714) (.lf 39750108 50334032)) (.spT (.lf 34936618 44161896) (.lf 39750108 50295213))))) (.spC (.spC (.spC (.spT (.lf 34876002 44119703) (.lf 39769517 50256015)) (.spT (.lf 34936618 44064470) (.lf 39750108 50197788))) (.spC (.spT (.lf 34876002 44022666) (.lf 39769517 50158979)) (.spT (.lf 34876002 43983829) (.lf 39769517 50120141)))) (.spC (.spC (.spT (.lf 34875969 43925655) (.lf 39769479 50061961)) (.spT (.lf 34875969 43886836) (.lf 39769479 50023142))) (.spC (.spT (.lf 34875986 43847948) (.lf 39769498 49984258)) (.spT (.lf 34893015 43806115) (.lf 39788917 49945420))))))) = true) ∧
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 59448066 79884099) (.lf 68707471 92364167)) (.spT (.lf 59524074 79661315) (.lf 68640374 91995133))) (.spC (.spT (.lf 59303184 79244393) (.lf 68540022 91694046)) (.spT (.lf 59140439 78815613) (.lf 68506572 91392991)))) (.spC (.spC (.spT (.lf 59082797 78560887) (.lf 68439801 91126007)) (.spT (.lf 59053948 78299679) (.lf 68406384 90858664))) (.spC (.spT (.lf 58996335 78278465) (.lf 68339646 90558245)) (.spT (.lf 58967528 78050878) (.lf 68306277 90324662))))) (.spC (.spC (.spC (.spT (.lf 58967640 77818199) (.lf 68306407 90092006)) (.spT (.lf 58938862 77590834) (.lf 68273070 89858651))) (.spC (.spT (.lf 58910083 77363420) (.lf 68239734 89625247)) (.spT (.lf 58910083 77163499) (.lf 68239734 89425326)))) (.spC (.spC (.spT (.lf 58910097 76963689) (.lf 68239750 89225519)) (.spT (.lf 58910097 76763768) (.lf 68239750 89025598))) (.spC (.spT (.lf 58910083 76597218) (.lf 68239734 88859045)) (.spT (.lf 58938862 76424546) (.lf 68273070 88692363)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58938286 76260795) (.lf 68272404 88528492)) (.spT (.lf 58967065 76088124) (.lf 68305740 88361812))) (.spC (.spT (.lf 58728950 75948550) (.lf 68339142 88228239)) (.spT (.lf 58728950 75781706) (.lf 68339142 88061395)))) (.spC (.spC (.spT (.lf 58757598 75642045) (.lf 68372478 87927725)) (.spT (.lf 58815007 75496436) (.lf 68439280 87794120))) (.spC (.spT (.lf 58843753 75390091) (.lf 68472731 87693785)) (.spT (.lf 58872499 75250279) (.lf 68506181 87559984))))) (.spC (.spC (.spC (.spT (.lf 58929571 75138173) (.lf 68572592 87459811)) (.spT (.lf 58987148 75025637) (.lf 68639590 87359314))) (.spC (.spT (.lf 59015936 74918957) (.lf 68673089 87258653)) (.spT (.lf 59073625 74806201) (.lf 68740219 87157959)))) (.spC (.spC (.spT (.lf 59131385 74726831) (.lf 68807430 87090666)) (.spT (.lf 59189159 74647523) (.lf 68874657 87023438))) (.spC (.spT (.lf 59246932 74534503) (.lf 68941885 86922498)) (.spT (.lf 59333805 74482643) (.lf 69042973 86888802))))))) = true) ∧
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 105504212 141947823) (.lf 123894855 167113965)) (.spT (.lf 105504212 141584850) (.lf 123894855 166267028))) (.spC (.spT (.lf 105504212 140798408) (.lf 123894855 165480586)) (.spT (.lf 105555728 139576209) (.lf 123955350 164754639)))) (.spC (.spC (.spT (.lf 105607043 138960904) (.lf 124015610 164151574)) (.spT (.lf 105710275 139299962) (.lf 124136837 163545438))) (.spC (.spT (.lf 105865023 138294414) (.lf 124318560 163061002)) (.spT (.lf 106020175 137832992) (.lf 124500756 162635877))))) (.spC (.spC (.spC (.spT (.lf 105787037 137405956) (.lf 124799453 162268347)) (.spT (.lf 106430286 137491929) (.lf 124982354 161902545))) (.spC (.spT (.lf 106742297 137114935) (.lf 125348753 161597114)) (.spT (.lf 106950982 136822011) (.lf 125593814 161352052)))) (.spC (.spC (.spT (.lf 107317008 136552576) (.lf 126023643 161166569)) (.spT (.lf 107579269 136307639) (.lf 126331619 160981783))) (.spC (.spT (.lf 107452597 136099296) (.lf 126764354 160857959)) (.spT (.lf 107767861 135902680) (.lf 127136279 160733984)))))) = true) ∧
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 197007067 266669343) (.lf 233489858 316833180)) (.spT (.lf 197199457 264112163) (.lf 233717875 314324988))) (.spC (.spT (.lf 197970145 262777617) (.lf 234631283 312270154)) (.spT (.lf 198744222 261207962) (.lf 235548708 310894017)))) (.spC (.spC (.spT (.lf 199906205 260907424) (.lf 236925872 309958484)) (.spT (.lf 201080972 259690960) (.lf 238318189 309030272))) (.spC (.spT (.lf 202456919 259119011) (.lf 239948941 308795940)) (.spT (.lf 203572490 259438796) (.lf 241830893 308560696))))) = true) ∧
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 377279350 515454273) (.lf 447145896 615014102)) (.spT (.lf 380103523 509651507) (.lf 451538292 608425508))) (.spC (.spT (.lf 384043410 506621145) (.lf 457279595 604864809)) (.spT (.lf 390085391 505540966) (.lf 464473768 603515901)))) = true) ∧
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 723514745 1005583286) (.lf 723514745 1005583286)) (.lf 857498957 1203209998)) (.spT (.spC (.lf 743532939 993469100) (.lf 743532939 993469100)) (.lf 1012030945 1377283557))) = true) ∧
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1370049132 1948173051) (.lf 1370049132 1948173051)) (.spC (.lf 1805973856 2658107602) (.lf 1805973856 2658107602))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B6_sub_67, c4_B6_sub_68, c4_B6_sub_69, c4_B6_sub_70, c4_B6_sub_71, c4_B6_sub_72, c4_B6_sub_73, c4_B6_bot_s1_2⟩

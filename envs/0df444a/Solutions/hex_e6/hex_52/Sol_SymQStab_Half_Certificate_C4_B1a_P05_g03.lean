-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P05_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:37:25.23691+00:00
-- url     : https://prove2.me/submissions/22ce1b28-af03-41ca-bfcc-4a1ad9b7aa83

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_96_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114881337 114881337) (.lf 121576085 130373529)) (.spT (.lf 113718638 113718638) (.lf 120392287 129071351))) (.spC (.lf 163481458 176490618) (.lf 163481458 176490618))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112635447 112635447) (.lf 119342095 127763048)) (.spT (.lf 111625157 111625157) (.lf 118296254 126484798))) (.spC (.lf 160477447 173032724) (.lf 160477447 173032724))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110681877 110681877) (.lf 117378330 125533382)) (.spT (.lf 109800340 109800340) (.lf 116576722 124388228))) (.spC (.lf 158144778 170259543) (.lf 158144778 170259543))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108975820 108975820) (.lf 115704635 123563193)) (.spT (.lf 108204065 108204065) (.lf 114805085 122663643))) (.lf 155999403 167684676)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107481241 107481241) (.lf 114104833 121921073)) (.spT (.lf 106803880 106803880) (.lf 113328232 121199943))) (.lf 154440778 165977186)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106168835 106168835) (.lf 112580434 120413455)) (.spT (.lf 105573250 105573250) (.lf 111919492 119752513))) (.lf 152643213 163767806)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105014521 105014521) (.lf 111406035 119334171)) (.spT (.lf 104490273 104490273) (.lf 110755173 118683308))) (.lf 151008194 162628052)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103998332 103998332) (.lf 110217000 118170999)) (.spT (.lf 103536707 103536707) (.lf 109787304 117795015))) (.lf 149542095 160698765)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p8 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103103569 103103569) (.lf 109280836 117305981)) (.spT (.lf 102697238 102697238) (.lf 108748279 116773423))) (.lf 154361014 154361014)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p9 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102316164 102316164) (.lf 108399233 116487592)) (.spT (.lf 101958919 101958919) (.lf 107868384 115956744))) (.lf 153340669 153340669)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p10 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101624181 101624181) (.lf 107535654 115652023)) (.spT (.lf 101310727 101310727) (.lf 107220608 115231962))) (.lf 152452560 152452560)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p11 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101017425 101017425) (.lf 107039080 114950855)) (.spT (.lf 100743223 100743223) (.lf 106727013 114586776))) (.lf 151682691 151682691)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p12 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100487142 100487142) (.lf 106524605 114300996)) (.spT (.lf 100248274 100248274) (.lf 106317359 113990127))) (.lf 151019029 151019029)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p13 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100025771 100025771) (.lf 106057947 113656213)) (.spT (.lf 99818842 99818842) (.lf 105954678 113449674))) (.lf 150451170 150451170)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p14 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 99626748 99626748) (.lf 105748288 113168420)) (.spT (.lf 99448799 99448799) (.lf 105645320 112962484))) (.lf 149970078 149970078)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_96_p15 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 99284350 99284350) (.lf 105490491 112731908)) (.spT (.lf 99132794 99132794) (.lf 105387774 112526474))) (.lf 149567864 149567864)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_96 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 114881337 114881337) (.lf 121576085 130373529)) (.spT (.lf 113718638 113718638) (.lf 120392287 129071351))) (.spC (.lf 163481458 176490618) (.lf 163481458 176490618))) (.spT (.spC (.spT (.lf 112635447 112635447) (.lf 119342095 127763048)) (.spT (.lf 111625157 111625157) (.lf 118296254 126484798))) (.spC (.lf 160477447 173032724) (.lf 160477447 173032724)))) (.spC (.spT (.spC (.spT (.lf 110681877 110681877) (.lf 117378330 125533382)) (.spT (.lf 109800340 109800340) (.lf 116576722 124388228))) (.spC (.lf 158144778 170259543) (.lf 158144778 170259543))) (.spT (.spC (.spT (.lf 108975820 108975820) (.lf 115704635 123563193)) (.spT (.lf 108204065 108204065) (.lf 114805085 122663643))) (.lf 155999403 167684676)))) (.spC (.spC (.spT (.spC (.spT (.lf 107481241 107481241) (.lf 114104833 121921073)) (.spT (.lf 106803880 106803880) (.lf 113328232 121199943))) (.lf 154440778 165977186)) (.spT (.spC (.spT (.lf 106168835 106168835) (.lf 112580434 120413455)) (.spT (.lf 105573250 105573250) (.lf 111919492 119752513))) (.lf 152643213 163767806))) (.spC (.spT (.spC (.spT (.lf 105014521 105014521) (.lf 111406035 119334171)) (.spT (.lf 104490273 104490273) (.lf 110755173 118683308))) (.lf 151008194 162628052)) (.spT (.spC (.spT (.lf 103998332 103998332) (.lf 110217000 118170999)) (.spT (.lf 103536707 103536707) (.lf 109787304 117795015))) (.lf 149542095 160698765))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103103569 103103569) (.lf 109280836 117305981)) (.spT (.lf 102697238 102697238) (.lf 108748279 116773423))) (.lf 154361014 154361014)) (.spT (.spC (.spT (.lf 102316164 102316164) (.lf 108399233 116487592)) (.spT (.lf 101958919 101958919) (.lf 107868384 115956744))) (.lf 153340669 153340669))) (.spC (.spT (.spC (.spT (.lf 101624181 101624181) (.lf 107535654 115652023)) (.spT (.lf 101310727 101310727) (.lf 107220608 115231962))) (.lf 152452560 152452560)) (.spT (.spC (.spT (.lf 101017425 101017425) (.lf 107039080 114950855)) (.spT (.lf 100743223 100743223) (.lf 106727013 114586776))) (.lf 151682691 151682691)))) (.spC (.spC (.spT (.spC (.spT (.lf 100487142 100487142) (.lf 106524605 114300996)) (.spT (.lf 100248274 100248274) (.lf 106317359 113990127))) (.lf 151019029 151019029)) (.spT (.spC (.spT (.lf 100025771 100025771) (.lf 106057947 113656213)) (.spT (.lf 99818842 99818842) (.lf 105954678 113449674))) (.lf 150451170 150451170))) (.spC (.spT (.spC (.spT (.lf 99626748 99626748) (.lf 105748288 113168420)) (.spT (.lf 99448799 99448799) (.lf 105645320 112962484))) (.lf 149970078 149970078)) (.spT (.spC (.spT (.lf 99284350 99284350) (.lf 105490491 112731908)) (.spT (.lf 99132794 99132794) (.lf 105387774 112526474))) (.lf 149567864 149567864)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) c4_B1a_sub_96_p0 c4_B1a_sub_96_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B1a_sub_96_p2 c4_B1a_sub_96_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B1a_sub_96_p4 c4_B1a_sub_96_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B1a_sub_96_p6 c4_B1a_sub_96_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B1a_sub_96_p8 c4_B1a_sub_96_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B1a_sub_96_p10 c4_B1a_sub_96_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B1a_sub_96_p12 c4_B1a_sub_96_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B1a_sub_96_p14 c4_B1a_sub_96_p15))))

private theorem c4_B1a_sub_97_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 214703710 214703710) (.lf 226254103 247330900)) (.spT (.lf 210990857 210990857) (.lf 222855907 242726892))) (.spC (.lf 307648416 339882015) (.lf 307648416 339882015))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_97_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 207773944 207773944) (.lf 219727543 238729569)) (.spT (.lf 204977810 204977810) (.lf 216959657 235322940))) (.spC (.lf 298773943 329036769) (.lf 298773943 329036769))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_97_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202541857 202541857) (.lf 214476015 232172138)) (.spT (.lf 200416681 200416681) (.lf 212389673 229668527))) (.spC (.lf 292767952 320926696) (.lf 292767952 320926696))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_97_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198561609 198561609) (.lf 210579135 227522333)) (.spT (.lf 196942850 196942850) (.lf 208843031 225990477))) (.spC (.lf 287945224 314052009) (.lf 287945224 314052009))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_97_p4 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195532102 195532102) (.lf 207306910 224627811)) (.spT (.lf 194305487 194305487) (.lf 205596125 222917026))) (.spC (.lf 283746009 310096860) (.lf 283746009 310096860))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_97_p5 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193242715 193242715) (.lf 204447759 222012130)) (.spT (.lf 192326444 192326444) (.lf 203350187 221014337))) (.spC (.lf 280978472 307504501) (.lf 280978472 307504501))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_97_p6 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191541763 191541763) (.lf 202569322 220156544)) (.spT (.lf 190875781 190875781) (.lf 201975857 219167436))) (.spC (.lf 279470639 305249140) (.lf 279470639 305249140))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_97_p7 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190317303 190317303) (.lf 201581758 218483627)) (.spT (.lf 189856557 189856557) (.lf 201187659 217695428))) (.spC (.lf 276511699 303441204) (.lf 276511699 303441204))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_97 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 214703710 214703710) (.lf 226254103 247330900)) (.spT (.lf 210990857 210990857) (.lf 222855907 242726892))) (.spC (.lf 307648416 339882015) (.lf 307648416 339882015))) (.spT (.spC (.spT (.lf 207773944 207773944) (.lf 219727543 238729569)) (.spT (.lf 204977810 204977810) (.lf 216959657 235322940))) (.spC (.lf 298773943 329036769) (.lf 298773943 329036769)))) (.spC (.spT (.spC (.spT (.lf 202541857 202541857) (.lf 214476015 232172138)) (.spT (.lf 200416681 200416681) (.lf 212389673 229668527))) (.spC (.lf 292767952 320926696) (.lf 292767952 320926696))) (.spT (.spC (.spT (.lf 198561609 198561609) (.lf 210579135 227522333)) (.spT (.lf 196942850 196942850) (.lf 208843031 225990477))) (.spC (.lf 287945224 314052009) (.lf 287945224 314052009))))) (.spC (.spC (.spT (.spC (.spT (.lf 195532102 195532102) (.lf 207306910 224627811)) (.spT (.lf 194305487 194305487) (.lf 205596125 222917026))) (.spC (.lf 283746009 310096860) (.lf 283746009 310096860))) (.spT (.spC (.spT (.lf 193242715 193242715) (.lf 204447759 222012130)) (.spT (.lf 192326444 192326444) (.lf 203350187 221014337))) (.spC (.lf 280978472 307504501) (.lf 280978472 307504501)))) (.spC (.spT (.spC (.spT (.lf 191541763 191541763) (.lf 202569322 220156544)) (.spT (.lf 190875781 190875781) (.lf 201975857 219167436))) (.spC (.lf 279470639 305249140) (.lf 279470639 305249140))) (.spT (.spC (.spT (.lf 190317303 190317303) (.lf 201581758 218483627)) (.spT (.lf 189856557 189856557) (.lf 201187659 217695428))) (.spC (.lf 276511699 303441204) (.lf 276511699 303441204)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B1a_sub_97_p0 c4_B1a_sub_97_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B1a_sub_97_p2 c4_B1a_sub_97_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B1a_sub_97_p4 c4_B1a_sub_97_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B1a_sub_97_p6 c4_B1a_sub_97_p7)))

private theorem c4_B1a_sub_98_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 387699121 435307434) (.lf 467912732 532232214)) (.spT (.lf 377987968 421674469) (.lf 417090171 468108335))) (.spC (.lf 577368564 668807412) (.spT (.lf 532710952 609622201) (.lf 570602526 658658355)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_98_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 370594979 411293562) (.lf 408932391 456819238)) (.spT (.lf 364779667 403193607) (.lf 403384858 448101687))) (.spC (.lf 555451971 634704350) (.lf 553282237 629280014))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_98_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 360442754 396718909) (.lf 398588964 441093071)) (.spT (.lf 356933088 393652689) (.lf 394707864 436823861))) (.spC (.lf 544618942 615253837) (.lf 544618942 615253837))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_98_p3 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 353383612 390812976) (.lf 390782742 433554838)) (.spT (.lf 351492021 388380983) (.lf 388690961 431653219))) (.spC (.lf 536175238 604306974) (.lf 536175238 604306974))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_98 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 387699121 435307434) (.lf 467912732 532232214)) (.spT (.lf 377987968 421674469) (.lf 417090171 468108335))) (.spC (.lf 577368564 668807412) (.spT (.lf 532710952 609622201) (.lf 570602526 658658355)))) (.spT (.spC (.spT (.lf 370594979 411293562) (.lf 408932391 456819238)) (.spT (.lf 364779667 403193607) (.lf 403384858 448101687))) (.spC (.lf 555451971 634704350) (.lf 553282237 629280014)))) (.spC (.spT (.spC (.spT (.lf 360442754 396718909) (.lf 398588964 441093071)) (.spT (.lf 356933088 393652689) (.lf 394707864 436823861))) (.spC (.lf 544618942 615253837) (.lf 544618942 615253837))) (.spT (.spC (.spT (.lf 353383612 390812976) (.lf 390782742 433554838)) (.spT (.lf 351492021 388380983) (.lf 388690961 431653219))) (.spC (.lf 536175238 604306974) (.lf 536175238 604306974))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B1a_sub_98_p0 c4_B1a_sub_98_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B1a_sub_98_p2 c4_B1a_sub_98_p3))

private theorem c4_B1a_sub_99_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 727169025 866271404) (.lf 727169025 866271404)) (.spC (.lf 872602830 1069565970) (.lf 872602830 1069565970))) (.spT (.spC (.lf 703604111 822155345) (.lf 703604111 822155345)) (.lf 844022958 1012400233))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_99_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 1013080819 1274987053) (.lf 1080619541 1380516305)) (.spT (.lf 980886280 1205435159) (.lf 1047369709 1303626069))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_99_p2 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 687957417 795546531) (.lf 827328101 977914553)) (.spT (.lf 681928579 780807927) (.lf 752472915 868988347))) (.spC (.lf 1025488152 1239137739) (.spT (.lf 955519429 1138170907) (.lf 1023485246 1230124660)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_99 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 727169025 866271404) (.lf 727169025 866271404)) (.spC (.lf 872602830 1069565970) (.lf 872602830 1069565970))) (.spT (.spC (.lf 703604111 822155345) (.lf 703604111 822155345)) (.lf 844022958 1012400233))) (.spC (.spT (.lf 1013080819 1274987053) (.lf 1080619541 1380516305)) (.spT (.lf 980886280 1205435159) (.lf 1047369709 1303626069)))) (.spT (.spC (.spT (.lf 687957417 795546531) (.lf 827328101 977914553)) (.spT (.lf 681928579 780807927) (.lf 752472915 868988347))) (.spC (.lf 1025488152 1239137739) (.spT (.lf 955519429 1138170907) (.lf 1023485246 1230124660))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B1a_sub_99_p0 c4_B1a_sub_99_p1) c4_B1a_sub_99_p2)

private theorem c4_B1a_sub_100_p0 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1323981684 1751426660) (.lf 1303294470 1699708626)) (.spC (.lf 1561619422 2178608785) (.lf 1561619422 2178608785))) (.spT (.spC (.lf 1278501397 1612048801) (.lf 1278501397 1612048801)) (.spC (.lf 1518903369 1999970165) (.lf 1518903369 1999970165)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_100_p1 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1790596352 2623913722) (.lf 1790596352 2623913722)) (.spC (.spT (.lf 2045105349 3233517804) (.lf 2097031852 3369325581)) (.lf 2009777233 3088279996))) (.spT (.lf 1742914298 2390058155) (.lf 1951775929 2778972915))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_100 :
    evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1323981684 1751426660) (.lf 1303294470 1699708626)) (.spC (.lf 1561619422 2178608785) (.lf 1561619422 2178608785))) (.spT (.spC (.lf 1278501397 1612048801) (.lf 1278501397 1612048801)) (.spC (.lf 1518903369 1999970165) (.lf 1518903369 1999970165)))) (.spC (.spT (.spC (.lf 1790596352 2623913722) (.lf 1790596352 2623913722)) (.spC (.spT (.lf 2045105349 3233517804) (.lf 2097031852 3369325581)) (.lf 2009777233 3088279996))) (.spT (.lf 1742914298 2390058155) (.lf 1951775929 2778972915)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B1a_sub_100_p0 c4_B1a_sub_100_p1)

theorem c4_B1a_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 114881337 114881337) (.lf 121576085 130373529)) (.spT (.lf 113718638 113718638) (.lf 120392287 129071351))) (.spC (.lf 163481458 176490618) (.lf 163481458 176490618))) (.spT (.spC (.spT (.lf 112635447 112635447) (.lf 119342095 127763048)) (.spT (.lf 111625157 111625157) (.lf 118296254 126484798))) (.spC (.lf 160477447 173032724) (.lf 160477447 173032724)))) (.spC (.spT (.spC (.spT (.lf 110681877 110681877) (.lf 117378330 125533382)) (.spT (.lf 109800340 109800340) (.lf 116576722 124388228))) (.spC (.lf 158144778 170259543) (.lf 158144778 170259543))) (.spT (.spC (.spT (.lf 108975820 108975820) (.lf 115704635 123563193)) (.spT (.lf 108204065 108204065) (.lf 114805085 122663643))) (.lf 155999403 167684676)))) (.spC (.spC (.spT (.spC (.spT (.lf 107481241 107481241) (.lf 114104833 121921073)) (.spT (.lf 106803880 106803880) (.lf 113328232 121199943))) (.lf 154440778 165977186)) (.spT (.spC (.spT (.lf 106168835 106168835) (.lf 112580434 120413455)) (.spT (.lf 105573250 105573250) (.lf 111919492 119752513))) (.lf 152643213 163767806))) (.spC (.spT (.spC (.spT (.lf 105014521 105014521) (.lf 111406035 119334171)) (.spT (.lf 104490273 104490273) (.lf 110755173 118683308))) (.lf 151008194 162628052)) (.spT (.spC (.spT (.lf 103998332 103998332) (.lf 110217000 118170999)) (.spT (.lf 103536707 103536707) (.lf 109787304 117795015))) (.lf 149542095 160698765))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103103569 103103569) (.lf 109280836 117305981)) (.spT (.lf 102697238 102697238) (.lf 108748279 116773423))) (.lf 154361014 154361014)) (.spT (.spC (.spT (.lf 102316164 102316164) (.lf 108399233 116487592)) (.spT (.lf 101958919 101958919) (.lf 107868384 115956744))) (.lf 153340669 153340669))) (.spC (.spT (.spC (.spT (.lf 101624181 101624181) (.lf 107535654 115652023)) (.spT (.lf 101310727 101310727) (.lf 107220608 115231962))) (.lf 152452560 152452560)) (.spT (.spC (.spT (.lf 101017425 101017425) (.lf 107039080 114950855)) (.spT (.lf 100743223 100743223) (.lf 106727013 114586776))) (.lf 151682691 151682691)))) (.spC (.spC (.spT (.spC (.spT (.lf 100487142 100487142) (.lf 106524605 114300996)) (.spT (.lf 100248274 100248274) (.lf 106317359 113990127))) (.lf 151019029 151019029)) (.spT (.spC (.spT (.lf 100025771 100025771) (.lf 106057947 113656213)) (.spT (.lf 99818842 99818842) (.lf 105954678 113449674))) (.lf 150451170 150451170))) (.spC (.spT (.spC (.spT (.lf 99626748 99626748) (.lf 105748288 113168420)) (.spT (.lf 99448799 99448799) (.lf 105645320 112962484))) (.lf 149970078 149970078)) (.spT (.spC (.spT (.lf 99284350 99284350) (.lf 105490491 112731908)) (.spT (.lf 99132794 99132794) (.lf 105387774 112526474))) (.lf 149567864 149567864)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 214703710 214703710) (.lf 226254103 247330900)) (.spT (.lf 210990857 210990857) (.lf 222855907 242726892))) (.spC (.lf 307648416 339882015) (.lf 307648416 339882015))) (.spT (.spC (.spT (.lf 207773944 207773944) (.lf 219727543 238729569)) (.spT (.lf 204977810 204977810) (.lf 216959657 235322940))) (.spC (.lf 298773943 329036769) (.lf 298773943 329036769)))) (.spC (.spT (.spC (.spT (.lf 202541857 202541857) (.lf 214476015 232172138)) (.spT (.lf 200416681 200416681) (.lf 212389673 229668527))) (.spC (.lf 292767952 320926696) (.lf 292767952 320926696))) (.spT (.spC (.spT (.lf 198561609 198561609) (.lf 210579135 227522333)) (.spT (.lf 196942850 196942850) (.lf 208843031 225990477))) (.spC (.lf 287945224 314052009) (.lf 287945224 314052009))))) (.spC (.spC (.spT (.spC (.spT (.lf 195532102 195532102) (.lf 207306910 224627811)) (.spT (.lf 194305487 194305487) (.lf 205596125 222917026))) (.spC (.lf 283746009 310096860) (.lf 283746009 310096860))) (.spT (.spC (.spT (.lf 193242715 193242715) (.lf 204447759 222012130)) (.spT (.lf 192326444 192326444) (.lf 203350187 221014337))) (.spC (.lf 280978472 307504501) (.lf 280978472 307504501)))) (.spC (.spT (.spC (.spT (.lf 191541763 191541763) (.lf 202569322 220156544)) (.spT (.lf 190875781 190875781) (.lf 201975857 219167436))) (.spC (.lf 279470639 305249140) (.lf 279470639 305249140))) (.spT (.spC (.spT (.lf 190317303 190317303) (.lf 201581758 218483627)) (.spT (.lf 189856557 189856557) (.lf 201187659 217695428))) (.spC (.lf 276511699 303441204) (.lf 276511699 303441204)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 387699121 435307434) (.lf 467912732 532232214)) (.spT (.lf 377987968 421674469) (.lf 417090171 468108335))) (.spC (.lf 577368564 668807412) (.spT (.lf 532710952 609622201) (.lf 570602526 658658355)))) (.spT (.spC (.spT (.lf 370594979 411293562) (.lf 408932391 456819238)) (.spT (.lf 364779667 403193607) (.lf 403384858 448101687))) (.spC (.lf 555451971 634704350) (.lf 553282237 629280014)))) (.spC (.spT (.spC (.spT (.lf 360442754 396718909) (.lf 398588964 441093071)) (.spT (.lf 356933088 393652689) (.lf 394707864 436823861))) (.spC (.lf 544618942 615253837) (.lf 544618942 615253837))) (.spT (.spC (.spT (.lf 353383612 390812976) (.lf 390782742 433554838)) (.spT (.lf 351492021 388380983) (.lf 388690961 431653219))) (.spC (.lf 536175238 604306974) (.lf 536175238 604306974))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 727169025 866271404) (.lf 727169025 866271404)) (.spC (.lf 872602830 1069565970) (.lf 872602830 1069565970))) (.spT (.spC (.lf 703604111 822155345) (.lf 703604111 822155345)) (.lf 844022958 1012400233))) (.spC (.spT (.lf 1013080819 1274987053) (.lf 1080619541 1380516305)) (.spT (.lf 980886280 1205435159) (.lf 1047369709 1303626069)))) (.spT (.spC (.spT (.lf 687957417 795546531) (.lf 827328101 977914553)) (.spT (.lf 681928579 780807927) (.lf 752472915 868988347))) (.spC (.lf 1025488152 1239137739) (.spT (.lf 955519429 1138170907) (.lf 1023485246 1230124660))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1323981684 1751426660) (.lf 1303294470 1699708626)) (.spC (.lf 1561619422 2178608785) (.lf 1561619422 2178608785))) (.spT (.spC (.lf 1278501397 1612048801) (.lf 1278501397 1612048801)) (.spC (.lf 1518903369 1999970165) (.lf 1518903369 1999970165)))) (.spC (.spT (.spC (.lf 1790596352 2623913722) (.lf 1790596352 2623913722)) (.spC (.spT (.lf 2045105349 3233517804) (.lf 2097031852 3369325581)) (.lf 2009777233 3088279996))) (.spT (.lf 1742914298 2390058155) (.lf 1951775929 2778972915)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B1a_sub_96, c4_B1a_sub_97, c4_B1a_sub_98, c4_B1a_sub_99, c4_B1a_sub_100, c4_B1a_bot_s1_1⟩

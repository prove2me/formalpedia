-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P08_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:12:31.182079+00:00
-- url     : https://prove2.me/submissions/f229cb46-a659-4c27-b06d-03a02b3dbf06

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

private theorem c4_B0a_sub_126_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩
      (.spC (.spT (.spC (.lf 206381571 214068113) (.lf 206381571 214068113)) (.lf 254042296 254042296)) (.spT (.spC (.lf 203225900 210278383) (.lf 203225900 210278383)) (.lf 249732597 249732597))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_126_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 297760448 297760448) (.lf 310869089 328324491)) (.spT (.lf 292778167 292778167) (.lf 306040055 322590012))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_126_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩
      (.spC (.spT (.spC (.lf 200039089 206916638) (.lf 200039089 206916638)) (.lf 246002668 246002668)) (.spT (.spC (.lf 197516772 203982438) (.lf 197516772 203982438)) (.lf 242764614 242764614))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_126_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 288469603 288469603) (.lf 301605500 317467996)) (.spT (.lf 284732591 284732591) (.lf 298084813 313067137))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_126_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩
      (.spC (.spT (.spC (.lf 195251751 201574536) (.lf 195251751 201574536)) (.lf 239947568 239947568)) (.spT (.spC (.lf 193164512 199291413) (.lf 193164512 199291413)) (.lf 237493767 237493767))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_126_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 281484765 281484765) (.lf 295103119 309427185)) (.spT (.lf 278658988 278658988) (.lf 292090399 305840613))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_126_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191665256 197358877) (.lf 235355652 235355652)) (.spT (.lf 189985619 195690099) (.lf 233493717 233493717))) (.spC (.spT (.lf 276199989 276199989) (.lf 290105528 303178204)) (.spT (.lf 274061859 274061859) (.lf 287847898 300638369)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_126_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191543604 191543604) (.lf 231874877 231874877)) (.spT (.lf 190342009 190342009) (.lf 230471218 230471218))) (.spC (.spT (.lf 272206151 272206151) (.lf 286055751 298354472)) (.spT (.lf 270600428 270600428) (.lf 284663074 296683261)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_126_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 189300916 189300916) (.lf 229259026 229259026)) (.spT (.lf 188403335 188403335) (.lf 228218030 228218030))) (.spC (.spT (.lf 269217136 269217136) (.lf 283278510 295067478)) (.spT (.lf 268032725 268032725) (.lf 282175186 293688323)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_126_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 187634660 187634660) (.lf 227330804 227330804)) (.spT (.lf 186982263 186982263) (.lf 226582285 226582285))) (.spC (.spT (.lf 267026948 267026948) (.lf 281079323 292372154)) (.spT (.lf 266182308 266182308) (.lf 280394432 291276328)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_126_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 186435176 186435176) (.lf 225959391 225959391)) (.spT (.lf 185983829 185983829) (.lf 225450707 225450707))) (.spC (.spT (.lf 265483606 265483606) (.lf 279835213 290363384)) (.spT (.lf 264917585 264917585) (.lf 279288126 289816297)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_126 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 206381571 214068113) (.lf 206381571 214068113)) (.lf 254042296 254042296)) (.spT (.spC (.lf 203225900 210278383) (.lf 203225900 210278383)) (.lf 249732597 249732597))) (.spC (.spT (.lf 297760448 297760448) (.lf 310869089 328324491)) (.spT (.lf 292778167 292778167) (.lf 306040055 322590012)))) (.spT (.spC (.spT (.spC (.lf 200039089 206916638) (.lf 200039089 206916638)) (.lf 246002668 246002668)) (.spT (.spC (.lf 197516772 203982438) (.lf 197516772 203982438)) (.lf 242764614 242764614))) (.spC (.spT (.lf 288469603 288469603) (.lf 301605500 317467996)) (.spT (.lf 284732591 284732591) (.lf 298084813 313067137))))) (.spC (.spT (.spC (.spT (.spC (.lf 195251751 201574536) (.lf 195251751 201574536)) (.lf 239947568 239947568)) (.spT (.spC (.lf 193164512 199291413) (.lf 193164512 199291413)) (.lf 237493767 237493767))) (.spC (.spT (.lf 281484765 281484765) (.lf 295103119 309427185)) (.spT (.lf 278658988 278658988) (.lf 292090399 305840613)))) (.spT (.spC (.spT (.lf 191665256 197358877) (.lf 235355652 235355652)) (.spT (.lf 189985619 195690099) (.lf 233493717 233493717))) (.spC (.spT (.lf 276199989 276199989) (.lf 290105528 303178204)) (.spT (.lf 274061859 274061859) (.lf 287847898 300638369)))))) (.spC (.spC (.spT (.spC (.spT (.lf 191543604 191543604) (.lf 231874877 231874877)) (.spT (.lf 190342009 190342009) (.lf 230471218 230471218))) (.spC (.spT (.lf 272206151 272206151) (.lf 286055751 298354472)) (.spT (.lf 270600428 270600428) (.lf 284663074 296683261)))) (.spT (.spC (.spT (.lf 189300916 189300916) (.lf 229259026 229259026)) (.spT (.lf 188403335 188403335) (.lf 228218030 228218030))) (.spC (.spT (.lf 269217136 269217136) (.lf 283278510 295067478)) (.spT (.lf 268032725 268032725) (.lf 282175186 293688323))))) (.spC (.spT (.spC (.spT (.lf 187634660 187634660) (.lf 227330804 227330804)) (.spT (.lf 186982263 186982263) (.lf 226582285 226582285))) (.spC (.spT (.lf 267026948 267026948) (.lf 281079323 292372154)) (.spT (.lf 266182308 266182308) (.lf 280394432 291276328)))) (.spT (.spC (.spT (.lf 186435176 186435176) (.lf 225959391 225959391)) (.spT (.lf 185983829 185983829) (.lf 225450707 225450707))) (.spC (.spT (.lf 265483606 265483606) (.lf 279835213 290363384)) (.spT (.lf 264917585 264917585) (.lf 279288126 289816297))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B0a_sub_126_p0 c4_B0a_sub_126_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B0a_sub_126_p2 c4_B0a_sub_126_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B0a_sub_126_p4 c4_B0a_sub_126_p5) c4_B0a_sub_126_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B0a_sub_126_p7 c4_B0a_sub_126_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B0a_sub_126_p9 c4_B0a_sub_126_p10)))

private theorem c4_B0a_sub_127_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 390350124 417620912) (.lf 387300513 413808899)) (.spC (.lf 470270946 510160812) (.lf 470270946 510160812))) (.spT (.spC (.lf 379465361 404415371) (.lf 379465361 404415371)) (.spC (.lf 457975435 494374832) (.lf 457975435 494374832)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_127_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 549075399 605388883) (.lf 627186543 700730427)) (.spT (.lf 535322065 586170957) (.lf 611476669 679124370))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_127_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 371794283 394865185) (.lf 371794283 394865185)) (.lf 448717238 482204790)) (.spT (.spC (.lf 366390296 387742171) (.lf 366390296 387742171)) (.lf 442195185 473812306))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_127_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 525885777 573047210) (.lf 600697979 662161745)) (.spT (.lf 517748279 561743238) (.lf 591402846 649478825))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_127_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 361968266 382079036) (.lf 361968266 382079036)) (.lf 437638356 467110374)) (.spT (.spC (.lf 359145901 377346709) (.lf 359145901 377346709)) (.lf 433451949 461715035))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_127_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 511419012 552895064) (.lf 548944517 595781354)) (.spT (.lf 507442966 546826799) (.lf 544676726 589379669))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_127_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 357053789 374582269) (.lf 357053789 374582269)) (.lf 430926987 457689616)) (.spT (.spC (.lf 355659048 372243672) (.lf 355659048 372243672)) (.lf 429243678 455026382))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_127_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 505535908 541827656) (.lf 541494529 584131916)) (.spT (.lf 503004655 538260422) (.lf 539912754 580441106))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_127 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 390350124 417620912) (.lf 387300513 413808899)) (.spC (.lf 470270946 510160812) (.lf 470270946 510160812))) (.spT (.spC (.lf 379465361 404415371) (.lf 379465361 404415371)) (.spC (.lf 457975435 494374832) (.lf 457975435 494374832)))) (.spC (.spT (.lf 549075399 605388883) (.lf 627186543 700730427)) (.spT (.lf 535322065 586170957) (.lf 611476669 679124370)))) (.spT (.spC (.spT (.spC (.lf 371794283 394865185) (.lf 371794283 394865185)) (.lf 448717238 482204790)) (.spT (.spC (.lf 366390296 387742171) (.lf 366390296 387742171)) (.lf 442195185 473812306))) (.spC (.spT (.lf 525885777 573047210) (.lf 600697979 662161745)) (.spT (.lf 517748279 561743238) (.lf 591402846 649478825))))) (.spC (.spT (.spC (.spT (.spC (.lf 361968266 382079036) (.lf 361968266 382079036)) (.lf 437638356 467110374)) (.spT (.spC (.lf 359145901 377346709) (.lf 359145901 377346709)) (.lf 433451949 461715035))) (.spC (.spT (.lf 511419012 552895064) (.lf 548944517 595781354)) (.spT (.lf 507442966 546826799) (.lf 544676726 589379669)))) (.spT (.spC (.spT (.spC (.lf 357053789 374582269) (.lf 357053789 374582269)) (.lf 430926987 457689616)) (.spT (.spC (.lf 355659048 372243672) (.lf 355659048 372243672)) (.lf 429243678 455026382))) (.spC (.spT (.lf 505535908 541827656) (.lf 541494529 584131916)) (.spT (.lf 503004655 538260422) (.lf 539912754 580441106)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0a_sub_127_p0 c4_B0a_sub_127_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0a_sub_127_p2 c4_B0a_sub_127_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0a_sub_127_p4 c4_B0a_sub_127_p5) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0a_sub_127_p6 c4_B0a_sub_127_p7)))

private theorem c4_B0a_sub_128_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spT (.spC (.lf 730270355 831274297) (.spT (.lf 687093856 772496147) (.lf 723851963 819150668))) (.spC (.lf 878213056 1026432754) (.lf 878213056 1026432754))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_128_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spT (.spC (.lf 705206206 790004229) (.spT (.lf 665472717 737931031) (.lf 701074138 783117450))) (.spC (.lf 849280592 975026073) (.lf 849280592 975026073))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_128_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 1021383412 1228205657) (.lf 1021383412 1228205657)) (.spC (.lf 1157852177 1430776480) (.lf 1157852177 1430776480))) (.spT (.spC (.lf 986163295 1160518653) (.lf 986163295 1160518653)) (.lf 1119985036 1351986683))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_128_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 690370016 766397088) (.lf 689021637 762351951)) (.spC (.lf 831717325 943453192) (.lf 831717325 943453192))) (.spT (.spC (.lf 683654354 753162603) (.lf 683654354 753162603)) (.spC (.lf 825100083 925549585) (.lf 825100083 925549585)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_128_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 967310754 1120701304) (.lf 1100872490 1304854607)) (.spT (.lf 958874905 1101429447) (.lf 1093277873 1277958718))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_128 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 730270355 831274297) (.spT (.lf 687093856 772496147) (.lf 723851963 819150668))) (.spC (.lf 878213056 1026432754) (.lf 878213056 1026432754))) (.spT (.spC (.lf 705206206 790004229) (.spT (.lf 665472717 737931031) (.lf 701074138 783117450))) (.spC (.lf 849280592 975026073) (.lf 849280592 975026073)))) (.spC (.spT (.spC (.lf 1021383412 1228205657) (.lf 1021383412 1228205657)) (.spC (.lf 1157852177 1430776480) (.lf 1157852177 1430776480))) (.spT (.spC (.lf 986163295 1160518653) (.lf 986163295 1160518653)) (.lf 1119985036 1351986683)))) (.spT (.spC (.spT (.spC (.lf 690370016 766397088) (.lf 689021637 762351951)) (.spC (.lf 831717325 943453192) (.lf 831717325 943453192))) (.spT (.spC (.lf 683654354 753162603) (.lf 683654354 753162603)) (.spC (.lf 825100083 925549585) (.lf 825100083 925549585)))) (.spC (.spT (.lf 967310754 1120701304) (.lf 1100872490 1304854607)) (.spT (.lf 958874905 1101429447) (.lf 1093277873 1277958718))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B0a_sub_128_p0 c4_B0a_sub_128_p1) c4_B0a_sub_128_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0a_sub_128_p3 c4_B0a_sub_128_p4))

private theorem c4_B0a_sub_129_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩
      (.spC (.spT (.spC (.lf 1291673346 1641250985) (.lf 1291673346 1641250985)) (.lf 1421636372 1856087825)) (.spT (.lf 1249510816 1548237334) (.lf 1378061311 1743634087))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_129_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.lf 1544367375 2075645348) (.lf 1666786740 2301650330)) (.spT (.lf 1496848379 1943036442) (.lf 1618543369 2149917926))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_129_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1228008718 1489403288) (.lf 1354347063 1676384039)) (.spT (.lf 1223466436 1458669150) (.lf 1283636917 1548924871))) (.spC (.spT (.lf 1474054252 1868291940) (.lf 1533975157 1964165387)) (.spT (.lf 1465434052 1823987848) (.lf 1525004542 1916322107)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_129_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩
      (.spC (.spT (.lf 1786154682 2536037991) (.spC (.lf 1901158605 2776827455) (.lf 1901158605 2776827455))) (.spT (.lf 1734568788 2362177493) (.lf 1842979337 2575501477))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_129_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423281942818459478260957981966336, 0, true⟩
      (.spC (.spT (.lf 2036274983 3104966797) (.lf 2060137580 3176554589)) (.lf 2012688786 3026346141)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_129_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423281942818459478260957981966336, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 2137977682 3371256409) (.lf 2121404211 3317392630)) (.lf 2175930163 3464193270)) (.spT (.lf 2100939683 3206005391) (.spC (.lf 2129663468 3269608057) (.lf 2129663468 3269608057)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_129_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 1950816708 2791672856) (.spC (.lf 2070822325 3071606743) (.lf 2058759282 3019333559))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_129_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1704747559 2256291336) (.lf 1763294445 2356165436)) (.lf 1753002843 2290985291)) (.spC (.spT (.lf 1921458207 2661633532) (.lf 2029492001 2862267722)) (.spT (.lf 1963945094 2669710544) (.lf 2017646717 2769442131)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_129 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.spC (.lf 1291673346 1641250985) (.lf 1291673346 1641250985)) (.lf 1421636372 1856087825)) (.spT (.lf 1249510816 1548237334) (.lf 1378061311 1743634087))) (.spC (.spT (.lf 1544367375 2075645348) (.lf 1666786740 2301650330)) (.spT (.lf 1496848379 1943036442) (.lf 1618543369 2149917926)))) (.spT (.spC (.spT (.lf 1228008718 1489403288) (.lf 1354347063 1676384039)) (.spT (.lf 1223466436 1458669150) (.lf 1283636917 1548924871))) (.spC (.spT (.lf 1474054252 1868291940) (.lf 1533975157 1964165387)) (.spT (.lf 1465434052 1823987848) (.lf 1525004542 1916322107))))) (.spC (.spT (.spC (.spT (.lf 1786154682 2536037991) (.spC (.lf 1901158605 2776827455) (.lf 1901158605 2776827455))) (.spT (.lf 1734568788 2362177493) (.lf 1842979337 2575501477))) (.spC (.spT (.spC (.spT (.lf 2036274983 3104966797) (.lf 2060137580 3176554589)) (.lf 2012688786 3026346141)) (.spC (.spT (.spC (.lf 2137977682 3371256409) (.lf 2121404211 3317392630)) (.lf 2175930163 3464193270)) (.spT (.lf 2100939683 3206005391) (.spC (.lf 2129663468 3269608057) (.lf 2129663468 3269608057))))) (.spT (.lf 1950816708 2791672856) (.spC (.lf 2070822325 3071606743) (.lf 2058759282 3019333559))))) (.spT (.spC (.spT (.lf 1704747559 2256291336) (.lf 1763294445 2356165436)) (.lf 1753002843 2290985291)) (.spC (.spT (.lf 1921458207 2661633532) (.lf 2029492001 2862267722)) (.spT (.lf 1963945094 2669710544) (.lf 2017646717 2769442131)))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423257184017673770655459999481856, 0, true⟩) (by decide +kernel) c4_B0a_sub_129_p0 c4_B0a_sub_129_p1) c4_B0a_sub_129_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩) (by decide +kernel) c4_B0a_sub_129_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423281942818459478260957981966336, 0, true⟩) (by decide +kernel) c4_B0a_sub_129_p4 c4_B0a_sub_129_p5) c4_B0a_sub_129_p6)) c4_B0a_sub_129_p7))

theorem c4_B0a_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 206381571 214068113) (.lf 206381571 214068113)) (.lf 254042296 254042296)) (.spT (.spC (.lf 203225900 210278383) (.lf 203225900 210278383)) (.lf 249732597 249732597))) (.spC (.spT (.lf 297760448 297760448) (.lf 310869089 328324491)) (.spT (.lf 292778167 292778167) (.lf 306040055 322590012)))) (.spT (.spC (.spT (.spC (.lf 200039089 206916638) (.lf 200039089 206916638)) (.lf 246002668 246002668)) (.spT (.spC (.lf 197516772 203982438) (.lf 197516772 203982438)) (.lf 242764614 242764614))) (.spC (.spT (.lf 288469603 288469603) (.lf 301605500 317467996)) (.spT (.lf 284732591 284732591) (.lf 298084813 313067137))))) (.spC (.spT (.spC (.spT (.spC (.lf 195251751 201574536) (.lf 195251751 201574536)) (.lf 239947568 239947568)) (.spT (.spC (.lf 193164512 199291413) (.lf 193164512 199291413)) (.lf 237493767 237493767))) (.spC (.spT (.lf 281484765 281484765) (.lf 295103119 309427185)) (.spT (.lf 278658988 278658988) (.lf 292090399 305840613)))) (.spT (.spC (.spT (.lf 191665256 197358877) (.lf 235355652 235355652)) (.spT (.lf 189985619 195690099) (.lf 233493717 233493717))) (.spC (.spT (.lf 276199989 276199989) (.lf 290105528 303178204)) (.spT (.lf 274061859 274061859) (.lf 287847898 300638369)))))) (.spC (.spC (.spT (.spC (.spT (.lf 191543604 191543604) (.lf 231874877 231874877)) (.spT (.lf 190342009 190342009) (.lf 230471218 230471218))) (.spC (.spT (.lf 272206151 272206151) (.lf 286055751 298354472)) (.spT (.lf 270600428 270600428) (.lf 284663074 296683261)))) (.spT (.spC (.spT (.lf 189300916 189300916) (.lf 229259026 229259026)) (.spT (.lf 188403335 188403335) (.lf 228218030 228218030))) (.spC (.spT (.lf 269217136 269217136) (.lf 283278510 295067478)) (.spT (.lf 268032725 268032725) (.lf 282175186 293688323))))) (.spC (.spT (.spC (.spT (.lf 187634660 187634660) (.lf 227330804 227330804)) (.spT (.lf 186982263 186982263) (.lf 226582285 226582285))) (.spC (.spT (.lf 267026948 267026948) (.lf 281079323 292372154)) (.spT (.lf 266182308 266182308) (.lf 280394432 291276328)))) (.spT (.spC (.spT (.lf 186435176 186435176) (.lf 225959391 225959391)) (.spT (.lf 185983829 185983829) (.lf 225450707 225450707))) (.spC (.spT (.lf 265483606 265483606) (.lf 279835213 290363384)) (.spT (.lf 264917585 264917585) (.lf 279288126 289816297))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 390350124 417620912) (.lf 387300513 413808899)) (.spC (.lf 470270946 510160812) (.lf 470270946 510160812))) (.spT (.spC (.lf 379465361 404415371) (.lf 379465361 404415371)) (.spC (.lf 457975435 494374832) (.lf 457975435 494374832)))) (.spC (.spT (.lf 549075399 605388883) (.lf 627186543 700730427)) (.spT (.lf 535322065 586170957) (.lf 611476669 679124370)))) (.spT (.spC (.spT (.spC (.lf 371794283 394865185) (.lf 371794283 394865185)) (.lf 448717238 482204790)) (.spT (.spC (.lf 366390296 387742171) (.lf 366390296 387742171)) (.lf 442195185 473812306))) (.spC (.spT (.lf 525885777 573047210) (.lf 600697979 662161745)) (.spT (.lf 517748279 561743238) (.lf 591402846 649478825))))) (.spC (.spT (.spC (.spT (.spC (.lf 361968266 382079036) (.lf 361968266 382079036)) (.lf 437638356 467110374)) (.spT (.spC (.lf 359145901 377346709) (.lf 359145901 377346709)) (.lf 433451949 461715035))) (.spC (.spT (.lf 511419012 552895064) (.lf 548944517 595781354)) (.spT (.lf 507442966 546826799) (.lf 544676726 589379669)))) (.spT (.spC (.spT (.spC (.lf 357053789 374582269) (.lf 357053789 374582269)) (.lf 430926987 457689616)) (.spT (.spC (.lf 355659048 372243672) (.lf 355659048 372243672)) (.lf 429243678 455026382))) (.spC (.spT (.lf 505535908 541827656) (.lf 541494529 584131916)) (.spT (.lf 503004655 538260422) (.lf 539912754 580441106)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 730270355 831274297) (.spT (.lf 687093856 772496147) (.lf 723851963 819150668))) (.spC (.lf 878213056 1026432754) (.lf 878213056 1026432754))) (.spT (.spC (.lf 705206206 790004229) (.spT (.lf 665472717 737931031) (.lf 701074138 783117450))) (.spC (.lf 849280592 975026073) (.lf 849280592 975026073)))) (.spC (.spT (.spC (.lf 1021383412 1228205657) (.lf 1021383412 1228205657)) (.spC (.lf 1157852177 1430776480) (.lf 1157852177 1430776480))) (.spT (.spC (.lf 986163295 1160518653) (.lf 986163295 1160518653)) (.lf 1119985036 1351986683)))) (.spT (.spC (.spT (.spC (.lf 690370016 766397088) (.lf 689021637 762351951)) (.spC (.lf 831717325 943453192) (.lf 831717325 943453192))) (.spT (.spC (.lf 683654354 753162603) (.lf 683654354 753162603)) (.spC (.lf 825100083 925549585) (.lf 825100083 925549585)))) (.spC (.spT (.lf 967310754 1120701304) (.lf 1100872490 1304854607)) (.spT (.lf 958874905 1101429447) (.lf 1093277873 1277958718))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.spC (.lf 1291673346 1641250985) (.lf 1291673346 1641250985)) (.lf 1421636372 1856087825)) (.spT (.lf 1249510816 1548237334) (.lf 1378061311 1743634087))) (.spC (.spT (.lf 1544367375 2075645348) (.lf 1666786740 2301650330)) (.spT (.lf 1496848379 1943036442) (.lf 1618543369 2149917926)))) (.spT (.spC (.spT (.lf 1228008718 1489403288) (.lf 1354347063 1676384039)) (.spT (.lf 1223466436 1458669150) (.lf 1283636917 1548924871))) (.spC (.spT (.lf 1474054252 1868291940) (.lf 1533975157 1964165387)) (.spT (.lf 1465434052 1823987848) (.lf 1525004542 1916322107))))) (.spC (.spT (.spC (.spT (.lf 1786154682 2536037991) (.spC (.lf 1901158605 2776827455) (.lf 1901158605 2776827455))) (.spT (.lf 1734568788 2362177493) (.lf 1842979337 2575501477))) (.spC (.spT (.spC (.spT (.lf 2036274983 3104966797) (.lf 2060137580 3176554589)) (.lf 2012688786 3026346141)) (.spC (.spT (.spC (.lf 2137977682 3371256409) (.lf 2121404211 3317392630)) (.lf 2175930163 3464193270)) (.spT (.lf 2100939683 3206005391) (.spC (.lf 2129663468 3269608057) (.lf 2129663468 3269608057))))) (.spT (.lf 1950816708 2791672856) (.spC (.lf 2070822325 3071606743) (.lf 2058759282 3019333559))))) (.spT (.spC (.spT (.lf 1704747559 2256291336) (.lf 1763294445 2356165436)) (.lf 1753002843 2290985291)) (.spC (.spT (.lf 1921458207 2661633532) (.lf 2029492001 2862267722)) (.spT (.lf 1963945094 2669710544) (.lf 2017646717 2769442131)))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B0a_sub_126, c4_B0a_sub_127, c4_B0a_sub_128, c4_B0a_sub_129, c4_B0a_bot_s1_1⟩

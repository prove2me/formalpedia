-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:16:56.223912+00:00
-- url     : https://prove2.me/submissions/8602a171-1ead-4abe-89a0-6f65dcd221da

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_80_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38274853 38274853) (.lf 48025600 48025600)) (.spT (.lf 38158520 38158520) (.lf 47934120 47934120))) (.spC (.spT (.lf 38046911 38046911) (.lf 47847192 47847192)) (.spT (.lf 37939812 37939812) (.lf 47764604 47764604)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37837023 37837023) (.lf 47686161 47686161)) (.spT (.lf 37738352 37738352) (.lf 47611676 47611676))) (.spC (.spT (.lf 37643622 37643622) (.lf 47540974 47540974)) (.spT (.lf 37552663 37552663) (.lf 47473891 47473891)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37465317 37465317) (.lf 47410270 47410270)) (.spT (.lf 37381432 37381432) (.lf 47349964 47349964))) (.spC (.spT (.lf 37300866 37300866) (.lf 47292835 47292835)) (.spT (.lf 37223485 37223485) (.lf 47238750 47238750)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37149160 37149160) (.lf 47187585 47187585)) (.spT (.lf 37077771 37077771) (.lf 47139222 47139222))) (.spC (.spT (.lf 37009202 37009202) (.lf 47093549 47093549)) (.spT (.lf 36943346 36943346) (.lf 47050460 47050460)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 36880097 36880097) (.lf 47009854 47009854)) (.spT (.lf 36819358 36819358) (.lf 46971635 46971635))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 36761035 36761035) (.lf 46935712 46935712)) (.spT (.spC (.lf 36401692 37048770) (.lf 36401692 37048770)) (.lf 46901999 46901999))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 36325754 36972970) (.lf 36325754 36972970)) (.lf 46870413 46870413)) (.spT (.spC (.lf 36290297 36937631) (.lf 36290297 36937631)) (.lf 46840875 46840875))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 36214564 36862006) (.lf 36214564 36862006)) (.lf 46813312 46813312)) (.spT (.spC (.lf 36196881 36824218) (.lf 36196881 36824218)) (.lf 46787652 46787652))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 36161669 36789223) (.lf 36161669 36789223)) (.lf 46763826 46763826)) (.spT (.spC (.lf 36126372 36713814) (.lf 36126372 36713814)) (.lf 46741771 46741771))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 36108724 36696244) (.lf 36038199 36660981)) (.lf 46721423 46721423)) (.spT (.spC (.spT (.lf 33749852 33749852) (.lf 36033308 36643561)) (.spT (.lf 33727546 33727546) (.lf 36015714 36625967))) (.lf 46702725 46702725))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33705666 33705666) (.lf 35993188 36603548)) (.spT (.lf 33684203 33684203) (.lf 35975622 36585982))) (.lf 46685618 46685618)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33663152 33663152) (.lf 35958056 36565965)) (.spT (.lf 33642505 33642505) (.lf 35940498 36548407))) (.lf 46670051 46670051)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33622257 33622257) (.lf 35917933 36525901)) (.spT (.lf 33602399 33602399) (.lf 35900403 36508371))) (.lf 46655970 46655970)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_80_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33582927 33582927) (.lf 35882882 36490909)) (.spT (.lf 33563834 33563834) (.lf 35882882 36473388))) (.lf 46643326 46643326)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_80 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38274853 38274853) (.lf 48025600 48025600)) (.spT (.lf 38158520 38158520) (.lf 47934120 47934120))) (.spC (.spT (.lf 38046911 38046911) (.lf 47847192 47847192)) (.spT (.lf 37939812 37939812) (.lf 47764604 47764604)))) (.spC (.spC (.spT (.lf 37837023 37837023) (.lf 47686161 47686161)) (.spT (.lf 37738352 37738352) (.lf 47611676 47611676))) (.spC (.spT (.lf 37643622 37643622) (.lf 47540974 47540974)) (.spT (.lf 37552663 37552663) (.lf 47473891 47473891))))) (.spC (.spC (.spC (.spT (.lf 37465317 37465317) (.lf 47410270 47410270)) (.spT (.lf 37381432 37381432) (.lf 47349964 47349964))) (.spC (.spT (.lf 37300866 37300866) (.lf 47292835 47292835)) (.spT (.lf 37223485 37223485) (.lf 47238750 47238750)))) (.spC (.spC (.spT (.lf 37149160 37149160) (.lf 47187585 47187585)) (.spT (.lf 37077771 37077771) (.lf 47139222 47139222))) (.spC (.spT (.lf 37009202 37009202) (.lf 47093549 47093549)) (.spT (.lf 36943346 36943346) (.lf 47050460 47050460)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36880097 36880097) (.lf 47009854 47009854)) (.spT (.lf 36819358 36819358) (.lf 46971635 46971635))) (.spC (.spT (.lf 36761035 36761035) (.lf 46935712 46935712)) (.spT (.spC (.lf 36401692 37048770) (.lf 36401692 37048770)) (.lf 46901999 46901999)))) (.spC (.spC (.spT (.spC (.lf 36325754 36972970) (.lf 36325754 36972970)) (.lf 46870413 46870413)) (.spT (.spC (.lf 36290297 36937631) (.lf 36290297 36937631)) (.lf 46840875 46840875))) (.spC (.spT (.spC (.lf 36214564 36862006) (.lf 36214564 36862006)) (.lf 46813312 46813312)) (.spT (.spC (.lf 36196881 36824218) (.lf 36196881 36824218)) (.lf 46787652 46787652))))) (.spC (.spC (.spC (.spT (.spC (.lf 36161669 36789223) (.lf 36161669 36789223)) (.lf 46763826 46763826)) (.spT (.spC (.lf 36126372 36713814) (.lf 36126372 36713814)) (.lf 46741771 46741771))) (.spC (.spT (.spC (.lf 36108724 36696244) (.lf 36038199 36660981)) (.lf 46721423 46721423)) (.spT (.spC (.spT (.lf 33749852 33749852) (.lf 36033308 36643561)) (.spT (.lf 33727546 33727546) (.lf 36015714 36625967))) (.lf 46702725 46702725)))) (.spC (.spC (.spT (.spC (.spT (.lf 33705666 33705666) (.lf 35993188 36603548)) (.spT (.lf 33684203 33684203) (.lf 35975622 36585982))) (.lf 46685618 46685618)) (.spT (.spC (.spT (.lf 33663152 33663152) (.lf 35958056 36565965)) (.spT (.lf 33642505 33642505) (.lf 35940498 36548407))) (.lf 46670051 46670051))) (.spC (.spT (.spC (.spT (.lf 33622257 33622257) (.lf 35917933 36525901)) (.spT (.lf 33602399 33602399) (.lf 35900403 36508371))) (.lf 46655970 46655970)) (.spT (.spC (.spT (.lf 33582927 33582927) (.lf 35882882 36490909)) (.spT (.lf 33563834 33563834) (.lf 35882882 36473388))) (.lf 46643326 46643326))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B0b_sub_80_p0 c4_B0b_sub_80_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B0b_sub_80_p2 c4_B0b_sub_80_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) c4_B0b_sub_80_p4 c4_B0b_sub_80_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) c4_B0b_sub_80_p6 c4_B0b_sub_80_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) c4_B0b_sub_80_p8 c4_B0b_sub_80_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B0b_sub_80_p10 c4_B0b_sub_80_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B0b_sub_80_p12 c4_B0b_sub_80_p13)))))

private theorem c4_B0b_sub_81_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33545113 33545113) (.lf 35869717 36459923)) (.spT (.lf 33526760 33526760) (.lf 35852211 36442418))) (.lf 46632072 46632072)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33508768 33508768) (.lf 35834705 36424979)) (.spT (.lf 33491131 33491131) (.lf 35817207 36407481))) (.lf 46622163 46622163)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33473844 33473844) (.lf 35812144 36402437)) (.spT (.lf 33456901 33456901) (.lf 35794666 36384960))) (.lf 46613555 46613555)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33440298 33440298) (.lf 35777197 36365017)) (.spT (.lf 33424028 33424028) (.lf 35759727 36347548))) (.lf 46606207 46606207)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33408087 33408087) (.lf 35759744 36345075)) (.spT (.lf 33392470 33392470) (.lf 35742284 36327614))) (.lf 46600077 46600077)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33377172 33377172) (.lf 35724831 36310231)) (.spT (.lf 33362188 33362188) (.lf 35707379 36292779))) (.lf 46595129 46595129)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33347512 33347512) (.lf 35697158 36290240)) (.spT (.lf 33333142 33333142) (.lf 35697158 36272826))) (.lf 46591326 46591326)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33319071 33319071) (.lf 35679728 36272865)) (.spT (.lf 33305296 33305296) (.lf 35662323 36255461))) (.lf 46588631 46588631)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33291812 33291812) (.lf 35662323 36238056)) (.spT (.lf 33278615 33278615) (.lf 35644918 36220651))) (.lf 46587011 46587011)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33265701 33265701) (.lf 35644918 36215567)) (.spT (.lf 33253066 33253066) (.lf 35627522 36215567))) (.lf 46586434 46586434)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33240705 33240705) (.lf 35627514 36198162)) (.spT (.lf 33228614 33228614) (.lf 35610117 36180766))) (.lf 46586868 46586868)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33216790 33216790) (.lf 35610126 36175695)) (.spT (.lf 33205229 33205229) (.lf 35592738 36175695))) (.lf 46588283 46588283)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33193927 33193927) (.lf 35587581 36158316)) (.spT (.lf 33182881 33182881) (.lf 35570213 36140948))) (.lf 46590650 46590650)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33172086 33172086) (.lf 35564989 36138355)) (.spT (.lf 33161540 33161540) (.lf 35564989 36138355))) (.lf 46593941 46593941)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p14 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33151238 33151238) (.lf 35547631 36121008)) (.spT (.lf 33141178 33141178) (.lf 35547631 36121008))) (.lf 46598129 46598129)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_81_p15 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33131356 33131356) (.lf 35547623 36103715)) (.spT (.lf 33121768 33121768) (.lf 35530283 36103715))) (.lf 46603188 46603188)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_81 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33545113 33545113) (.lf 35869717 36459923)) (.spT (.lf 33526760 33526760) (.lf 35852211 36442418))) (.lf 46632072 46632072)) (.spT (.spC (.spT (.lf 33508768 33508768) (.lf 35834705 36424979)) (.spT (.lf 33491131 33491131) (.lf 35817207 36407481))) (.lf 46622163 46622163))) (.spC (.spT (.spC (.spT (.lf 33473844 33473844) (.lf 35812144 36402437)) (.spT (.lf 33456901 33456901) (.lf 35794666 36384960))) (.lf 46613555 46613555)) (.spT (.spC (.spT (.lf 33440298 33440298) (.lf 35777197 36365017)) (.spT (.lf 33424028 33424028) (.lf 35759727 36347548))) (.lf 46606207 46606207)))) (.spC (.spC (.spT (.spC (.spT (.lf 33408087 33408087) (.lf 35759744 36345075)) (.spT (.lf 33392470 33392470) (.lf 35742284 36327614))) (.lf 46600077 46600077)) (.spT (.spC (.spT (.lf 33377172 33377172) (.lf 35724831 36310231)) (.spT (.lf 33362188 33362188) (.lf 35707379 36292779))) (.lf 46595129 46595129))) (.spC (.spT (.spC (.spT (.lf 33347512 33347512) (.lf 35697158 36290240)) (.spT (.lf 33333142 33333142) (.lf 35697158 36272826))) (.lf 46591326 46591326)) (.spT (.spC (.spT (.lf 33319071 33319071) (.lf 35679728 36272865)) (.spT (.lf 33305296 33305296) (.lf 35662323 36255461))) (.lf 46588631 46588631))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33291812 33291812) (.lf 35662323 36238056)) (.spT (.lf 33278615 33278615) (.lf 35644918 36220651))) (.lf 46587011 46587011)) (.spT (.spC (.spT (.lf 33265701 33265701) (.lf 35644918 36215567)) (.spT (.lf 33253066 33253066) (.lf 35627522 36215567))) (.lf 46586434 46586434))) (.spC (.spT (.spC (.spT (.lf 33240705 33240705) (.lf 35627514 36198162)) (.spT (.lf 33228614 33228614) (.lf 35610117 36180766))) (.lf 46586868 46586868)) (.spT (.spC (.spT (.lf 33216790 33216790) (.lf 35610126 36175695)) (.spT (.lf 33205229 33205229) (.lf 35592738 36175695))) (.lf 46588283 46588283)))) (.spC (.spC (.spT (.spC (.spT (.lf 33193927 33193927) (.lf 35587581 36158316)) (.spT (.lf 33182881 33182881) (.lf 35570213 36140948))) (.lf 46590650 46590650)) (.spT (.spC (.spT (.lf 33172086 33172086) (.lf 35564989 36138355)) (.spT (.lf 33161540 33161540) (.lf 35564989 36138355))) (.lf 46593941 46593941))) (.spC (.spT (.spC (.spT (.lf 33151238 33151238) (.lf 35547631 36121008)) (.spT (.lf 33141178 33141178) (.lf 35547631 36121008))) (.lf 46598129 46598129)) (.spT (.spC (.spT (.lf 33131356 33131356) (.lf 35547623 36103715)) (.spT (.lf 33121768 33121768) (.lf 35530283 36103715))) (.lf 46603188 46603188)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B0b_sub_81_p0 c4_B0b_sub_81_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B0b_sub_81_p2 c4_B0b_sub_81_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B0b_sub_81_p4 c4_B0b_sub_81_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B0b_sub_81_p6 c4_B0b_sub_81_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B0b_sub_81_p8 c4_B0b_sub_81_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B0b_sub_81_p10 c4_B0b_sub_81_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B0b_sub_81_p12 c4_B0b_sub_81_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B0b_sub_81_p14 c4_B0b_sub_81_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38274853 38274853) (.lf 48025600 48025600)) (.spT (.lf 38158520 38158520) (.lf 47934120 47934120))) (.spC (.spT (.lf 38046911 38046911) (.lf 47847192 47847192)) (.spT (.lf 37939812 37939812) (.lf 47764604 47764604)))) (.spC (.spC (.spT (.lf 37837023 37837023) (.lf 47686161 47686161)) (.spT (.lf 37738352 37738352) (.lf 47611676 47611676))) (.spC (.spT (.lf 37643622 37643622) (.lf 47540974 47540974)) (.spT (.lf 37552663 37552663) (.lf 47473891 47473891))))) (.spC (.spC (.spC (.spT (.lf 37465317 37465317) (.lf 47410270 47410270)) (.spT (.lf 37381432 37381432) (.lf 47349964 47349964))) (.spC (.spT (.lf 37300866 37300866) (.lf 47292835 47292835)) (.spT (.lf 37223485 37223485) (.lf 47238750 47238750)))) (.spC (.spC (.spT (.lf 37149160 37149160) (.lf 47187585 47187585)) (.spT (.lf 37077771 37077771) (.lf 47139222 47139222))) (.spC (.spT (.lf 37009202 37009202) (.lf 47093549 47093549)) (.spT (.lf 36943346 36943346) (.lf 47050460 47050460)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36880097 36880097) (.lf 47009854 47009854)) (.spT (.lf 36819358 36819358) (.lf 46971635 46971635))) (.spC (.spT (.lf 36761035 36761035) (.lf 46935712 46935712)) (.spT (.spC (.lf 36401692 37048770) (.lf 36401692 37048770)) (.lf 46901999 46901999)))) (.spC (.spC (.spT (.spC (.lf 36325754 36972970) (.lf 36325754 36972970)) (.lf 46870413 46870413)) (.spT (.spC (.lf 36290297 36937631) (.lf 36290297 36937631)) (.lf 46840875 46840875))) (.spC (.spT (.spC (.lf 36214564 36862006) (.lf 36214564 36862006)) (.lf 46813312 46813312)) (.spT (.spC (.lf 36196881 36824218) (.lf 36196881 36824218)) (.lf 46787652 46787652))))) (.spC (.spC (.spC (.spT (.spC (.lf 36161669 36789223) (.lf 36161669 36789223)) (.lf 46763826 46763826)) (.spT (.spC (.lf 36126372 36713814) (.lf 36126372 36713814)) (.lf 46741771 46741771))) (.spC (.spT (.spC (.lf 36108724 36696244) (.lf 36038199 36660981)) (.lf 46721423 46721423)) (.spT (.spC (.spT (.lf 33749852 33749852) (.lf 36033308 36643561)) (.spT (.lf 33727546 33727546) (.lf 36015714 36625967))) (.lf 46702725 46702725)))) (.spC (.spC (.spT (.spC (.spT (.lf 33705666 33705666) (.lf 35993188 36603548)) (.spT (.lf 33684203 33684203) (.lf 35975622 36585982))) (.lf 46685618 46685618)) (.spT (.spC (.spT (.lf 33663152 33663152) (.lf 35958056 36565965)) (.spT (.lf 33642505 33642505) (.lf 35940498 36548407))) (.lf 46670051 46670051))) (.spC (.spT (.spC (.spT (.lf 33622257 33622257) (.lf 35917933 36525901)) (.spT (.lf 33602399 33602399) (.lf 35900403 36508371))) (.lf 46655970 46655970)) (.spT (.spC (.spT (.lf 33582927 33582927) (.lf 35882882 36490909)) (.spT (.lf 33563834 33563834) (.lf 35882882 36473388))) (.lf 46643326 46643326))))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33545113 33545113) (.lf 35869717 36459923)) (.spT (.lf 33526760 33526760) (.lf 35852211 36442418))) (.lf 46632072 46632072)) (.spT (.spC (.spT (.lf 33508768 33508768) (.lf 35834705 36424979)) (.spT (.lf 33491131 33491131) (.lf 35817207 36407481))) (.lf 46622163 46622163))) (.spC (.spT (.spC (.spT (.lf 33473844 33473844) (.lf 35812144 36402437)) (.spT (.lf 33456901 33456901) (.lf 35794666 36384960))) (.lf 46613555 46613555)) (.spT (.spC (.spT (.lf 33440298 33440298) (.lf 35777197 36365017)) (.spT (.lf 33424028 33424028) (.lf 35759727 36347548))) (.lf 46606207 46606207)))) (.spC (.spC (.spT (.spC (.spT (.lf 33408087 33408087) (.lf 35759744 36345075)) (.spT (.lf 33392470 33392470) (.lf 35742284 36327614))) (.lf 46600077 46600077)) (.spT (.spC (.spT (.lf 33377172 33377172) (.lf 35724831 36310231)) (.spT (.lf 33362188 33362188) (.lf 35707379 36292779))) (.lf 46595129 46595129))) (.spC (.spT (.spC (.spT (.lf 33347512 33347512) (.lf 35697158 36290240)) (.spT (.lf 33333142 33333142) (.lf 35697158 36272826))) (.lf 46591326 46591326)) (.spT (.spC (.spT (.lf 33319071 33319071) (.lf 35679728 36272865)) (.spT (.lf 33305296 33305296) (.lf 35662323 36255461))) (.lf 46588631 46588631))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33291812 33291812) (.lf 35662323 36238056)) (.spT (.lf 33278615 33278615) (.lf 35644918 36220651))) (.lf 46587011 46587011)) (.spT (.spC (.spT (.lf 33265701 33265701) (.lf 35644918 36215567)) (.spT (.lf 33253066 33253066) (.lf 35627522 36215567))) (.lf 46586434 46586434))) (.spC (.spT (.spC (.spT (.lf 33240705 33240705) (.lf 35627514 36198162)) (.spT (.lf 33228614 33228614) (.lf 35610117 36180766))) (.lf 46586868 46586868)) (.spT (.spC (.spT (.lf 33216790 33216790) (.lf 35610126 36175695)) (.spT (.lf 33205229 33205229) (.lf 35592738 36175695))) (.lf 46588283 46588283)))) (.spC (.spC (.spT (.spC (.spT (.lf 33193927 33193927) (.lf 35587581 36158316)) (.spT (.lf 33182881 33182881) (.lf 35570213 36140948))) (.lf 46590650 46590650)) (.spT (.spC (.spT (.lf 33172086 33172086) (.lf 35564989 36138355)) (.spT (.lf 33161540 33161540) (.lf 35564989 36138355))) (.lf 46593941 46593941))) (.spC (.spT (.spC (.spT (.lf 33151238 33151238) (.lf 35547631 36121008)) (.spT (.lf 33141178 33141178) (.lf 35547631 36121008))) (.lf 46598129 46598129)) (.spT (.spC (.spT (.lf 33131356 33131356) (.lf 35547623 36103715)) (.spT (.lf 33121768 33121768) (.lf 35530283 36103715))) (.lf 46603188 46603188)))))) = true) :=
  ⟨c4_B0b_sub_80, c4_B0b_sub_81⟩

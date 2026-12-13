-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:12.934526+00:00
-- url     : https://prove2.me/submissions/0d5f4e3e-9ce8-44f8-a639-893b3169da38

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_44_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 183051014 210739453) (.lf 183051014 210739453)) (.lf 248848153 291720547)) (.spT (.spC (.lf 184423238 211826626) (.lf 184423238 211826626)) (.lf 251292634 294029131))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_44_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 186018995 213136856) (.lf 186018995 213136856)) (.lf 274629402 274629402)) (.spT (.spC (.lf 187627339 214675557) (.lf 187627339 214675557)) (.lf 277128173 277128173))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_44_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 188906116 215676945) (.lf 189275796 216046625)) (.lf 279632080 279632080)) (.spT (.spC (.spT (.lf 184271799 184271799) (.lf 190573301 217240769)) (.spT (.lf 184968086 184968086) (.lf 191319915 217987384))) (.lf 282126190 282126190))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_44_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 185668001 185668001) (.lf 192188168 218697968)) (.spT (.lf 186370423 186370423) (.lf 193033571 219449437))) (.lf 284601434 284601434)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_44_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 187074424 187074424) (.lf 193884504 220195728)) (.spT (.lf 187779234 187779234) (.lf 194643347 220954572))) (.lf 287052401 287052401)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_44 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 183051014 210739453) (.lf 183051014 210739453)) (.lf 248848153 291720547)) (.spT (.spC (.lf 184423238 211826626) (.lf 184423238 211826626)) (.lf 251292634 294029131))) (.spC (.spT (.spC (.lf 186018995 213136856) (.lf 186018995 213136856)) (.lf 274629402 274629402)) (.spT (.spC (.lf 187627339 214675557) (.lf 187627339 214675557)) (.lf 277128173 277128173)))) (.spC (.spC (.spT (.spC (.lf 188906116 215676945) (.lf 189275796 216046625)) (.lf 279632080 279632080)) (.spT (.spC (.spT (.lf 184271799 184271799) (.lf 190573301 217240769)) (.spT (.lf 184968086 184968086) (.lf 191319915 217987384))) (.lf 282126190 282126190))) (.spC (.spT (.spC (.spT (.lf 185668001 185668001) (.lf 192188168 218697968)) (.spT (.lf 186370423 186370423) (.lf 193033571 219449437))) (.lf 284601434 284601434)) (.spT (.spC (.spT (.lf 187074424 187074424) (.lf 193884504 220195728)) (.spT (.lf 187779234 187779234) (.lf 194643347 220954572))) (.lf 287052401 287052401))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B1b_sub_44_p0 c4_B1b_sub_44_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B1b_sub_44_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B1b_sub_44_p3 c4_B1b_sub_44_p4)))

private theorem c4_B1b_sub_45_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 314336513 374383869) (.lf 346108161 416295404)) (.spT (.lf 317666009 377248536) (.lf 350528010 419695287))) (.spC (.lf 475480032 590457594) (.lf 475480032 590457594))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_45_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 321401402 380567819) (.lf 354649823 423513696)) (.spT (.lf 324874305 383935936) (.lf 358481992 427345865))) (.lf 488866059 601974065)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_45_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 328412783 386878997) (.lf 362386519 430761740)) (.spT (.lf 331246014 389964611) (.lf 366302287 434321529))) (.lf 498686885 612271425)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_45_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 334890353 393106747) (.lf 369534183 437855027)) (.spT (.lf 338180042 396297178) (.lf 373164184 441485029))) (.lf 509383363 621721340)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_45 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 314336513 374383869) (.lf 346108161 416295404)) (.spT (.lf 317666009 377248536) (.lf 350528010 419695287))) (.spC (.lf 475480032 590457594) (.lf 475480032 590457594))) (.spT (.spC (.spT (.lf 321401402 380567819) (.lf 354649823 423513696)) (.spT (.lf 324874305 383935936) (.lf 358481992 427345865))) (.lf 488866059 601974065))) (.spC (.spT (.spC (.spT (.lf 328412783 386878997) (.lf 362386519 430761740)) (.spT (.lf 331246014 389964611) (.lf 366302287 434321529))) (.lf 498686885 612271425)) (.spT (.spC (.spT (.lf 334890353 393106747) (.lf 369534183 437855027)) (.spT (.lf 338180042 396297178) (.lf 373164184 441485029))) (.lf 509383363 621721340)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B1b_sub_45_p0 c4_B1b_sub_45_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B1b_sub_45_p2 c4_B1b_sub_45_p3))

private theorem c4_B1b_sub_46_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 600050925 770245773) (.lf 659283420 860382178)) (.spT (.lf 614039279 783395234) (.lf 677560584 877353831))) (.spC (.lf 905604002 1256331250) (.lf 905604002 1256331250))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_46_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 630529225 798016748) (.lf 692770307 892731439)) (.spT (.lf 641525579 811069549) (.lf 707890294 907851426))) (.spC (.lf 949116507 1300463512) (.lf 949116507 1300463512))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_46 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 600050925 770245773) (.lf 659283420 860382178)) (.spT (.lf 614039279 783395234) (.lf 677560584 877353831))) (.spC (.lf 905604002 1256331250) (.lf 905604002 1256331250))) (.spT (.spC (.spT (.lf 630529225 798016748) (.lf 692770307 892731439)) (.spT (.lf 641525579 811069549) (.lf 707890294 907851426))) (.spC (.lf 949116507 1300463512) (.lf 949116507 1300463512)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B1b_sub_46_p0 c4_B1b_sub_46_p1)

theorem c4_B1b_sub_47 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1128959301 1677894725) (.lf 1128959301 1677894725)) (.lf 1237745529 1900302124)) (.spT (.lf 1184818691 1729674783) (.lf 1296211901 1957524531))) (.spC (.lf 1651081291 2904634518) (.lf 1690707242 2942609388))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1b_sub_49_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16822873 16822873) (.lf 18444230 20154393)) (.spT (.lf 16777683 16777683) (.lf 18408241 20109407))) (.spT (.lf 16710544 16710544) (.lf 18336176 20037342))) (.lf 27937610 30543259)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_49_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16622209 16622209) (.lf 18271888 19948505)) (.spT (.lf 16535200 16535200) (.lf 18183275 19859893))) (.spC (.lf 27850631 30352309) (.lf 27850631 30352309))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_49_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16449488 16449488) (.lf 18112392 19775846)) (.spT (.lf 16365044 16365044) (.lf 18041916 19687751))) (.spC (.lf 27688088 30243486) (.lf 27688088 30243486))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_49_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16281839 16281839) (.lf 17962797 19604389)) (.spT (.lf 16199848 16199848) (.lf 17892767 19516851))) (.spC (.lf 27512932 30132003) (.lf 27512932 30132003))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_49_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16119043 16119043) (.lf 17821390 19432147)) (.spT (.lf 16039399 16039399) (.lf 17743454 19345551))) (.spC (.lf 27352170 29968126) (.lf 27352170 29968126))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_49_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15960892 15960892) (.lf 17665686 19269242)) (.spT (.lf 15883498 15883498) (.lf 17596747 19183068))) (.spC (.lf 27219005 29788396) (.lf 27219005 29788396))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_49_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15807193 15807193) (.lf 17534664 19113218)) (.spT (.lf 15731954 15731954) (.lf 17457982 19036536))) (.spC (.lf 27221160 29689228) (.lf 27221160 29689228))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_49_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15657760 15657760) (.lf 17389957 18960068)) (.spT (.lf 15584589 15584589) (.lf 17339109 18892271))) (.spC (.lf 27075451 29530314) (.lf 27075451 29530314))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_49 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16822873 16822873) (.lf 18444230 20154393)) (.spT (.lf 16777683 16777683) (.lf 18408241 20109407))) (.spT (.lf 16710544 16710544) (.lf 18336176 20037342))) (.lf 27937610 30543259)) (.spT (.spC (.spT (.lf 16622209 16622209) (.lf 18271888 19948505)) (.spT (.lf 16535200 16535200) (.lf 18183275 19859893))) (.spC (.lf 27850631 30352309) (.lf 27850631 30352309)))) (.spC (.spT (.spC (.spT (.lf 16449488 16449488) (.lf 18112392 19775846)) (.spT (.lf 16365044 16365044) (.lf 18041916 19687751))) (.spC (.lf 27688088 30243486) (.lf 27688088 30243486))) (.spT (.spC (.spT (.lf 16281839 16281839) (.lf 17962797 19604389)) (.spT (.lf 16199848 16199848) (.lf 17892767 19516851))) (.spC (.lf 27512932 30132003) (.lf 27512932 30132003))))) (.spC (.spC (.spT (.spC (.spT (.lf 16119043 16119043) (.lf 17821390 19432147)) (.spT (.lf 16039399 16039399) (.lf 17743454 19345551))) (.spC (.lf 27352170 29968126) (.lf 27352170 29968126))) (.spT (.spC (.spT (.lf 15960892 15960892) (.lf 17665686 19269242)) (.spT (.lf 15883498 15883498) (.lf 17596747 19183068))) (.spC (.lf 27219005 29788396) (.lf 27219005 29788396)))) (.spC (.spT (.spC (.spT (.lf 15807193 15807193) (.lf 17534664 19113218)) (.spT (.lf 15731954 15731954) (.lf 17457982 19036536))) (.spC (.lf 27221160 29689228) (.lf 27221160 29689228))) (.spT (.spC (.spT (.lf 15657760 15657760) (.lf 17389957 18960068)) (.spT (.lf 15584589 15584589) (.lf 17339109 18892271))) (.spC (.lf 27075451 29530314) (.lf 27075451 29530314)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩) (by decide +kernel) c4_B1b_sub_49_p0 c4_B1b_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩) (by decide +kernel) c4_B1b_sub_49_p2 c4_B1b_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩) (by decide +kernel) c4_B1b_sub_49_p4 c4_B1b_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) c4_B1b_sub_49_p6 c4_B1b_sub_49_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 183051014 210739453) (.lf 183051014 210739453)) (.lf 248848153 291720547)) (.spT (.spC (.lf 184423238 211826626) (.lf 184423238 211826626)) (.lf 251292634 294029131))) (.spC (.spT (.spC (.lf 186018995 213136856) (.lf 186018995 213136856)) (.lf 274629402 274629402)) (.spT (.spC (.lf 187627339 214675557) (.lf 187627339 214675557)) (.lf 277128173 277128173)))) (.spC (.spC (.spT (.spC (.lf 188906116 215676945) (.lf 189275796 216046625)) (.lf 279632080 279632080)) (.spT (.spC (.spT (.lf 184271799 184271799) (.lf 190573301 217240769)) (.spT (.lf 184968086 184968086) (.lf 191319915 217987384))) (.lf 282126190 282126190))) (.spC (.spT (.spC (.spT (.lf 185668001 185668001) (.lf 192188168 218697968)) (.spT (.lf 186370423 186370423) (.lf 193033571 219449437))) (.lf 284601434 284601434)) (.spT (.spC (.spT (.lf 187074424 187074424) (.lf 193884504 220195728)) (.spT (.lf 187779234 187779234) (.lf 194643347 220954572))) (.lf 287052401 287052401))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 314336513 374383869) (.lf 346108161 416295404)) (.spT (.lf 317666009 377248536) (.lf 350528010 419695287))) (.spC (.lf 475480032 590457594) (.lf 475480032 590457594))) (.spT (.spC (.spT (.lf 321401402 380567819) (.lf 354649823 423513696)) (.spT (.lf 324874305 383935936) (.lf 358481992 427345865))) (.lf 488866059 601974065))) (.spC (.spT (.spC (.spT (.lf 328412783 386878997) (.lf 362386519 430761740)) (.spT (.lf 331246014 389964611) (.lf 366302287 434321529))) (.lf 498686885 612271425)) (.spT (.spC (.spT (.lf 334890353 393106747) (.lf 369534183 437855027)) (.spT (.lf 338180042 396297178) (.lf 373164184 441485029))) (.lf 509383363 621721340)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 600050925 770245773) (.lf 659283420 860382178)) (.spT (.lf 614039279 783395234) (.lf 677560584 877353831))) (.spC (.lf 905604002 1256331250) (.lf 905604002 1256331250))) (.spT (.spC (.spT (.lf 630529225 798016748) (.lf 692770307 892731439)) (.spT (.lf 641525579 811069549) (.lf 707890294 907851426))) (.spC (.lf 949116507 1300463512) (.lf 949116507 1300463512)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1128959301 1677894725) (.lf 1128959301 1677894725)) (.lf 1237745529 1900302124)) (.spT (.lf 1184818691 1729674783) (.lf 1296211901 1957524531))) (.spC (.lf 1651081291 2904634518) (.lf 1690707242 2942609388))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16822873 16822873) (.lf 18444230 20154393)) (.spT (.lf 16777683 16777683) (.lf 18408241 20109407))) (.spT (.lf 16710544 16710544) (.lf 18336176 20037342))) (.lf 27937610 30543259)) (.spT (.spC (.spT (.lf 16622209 16622209) (.lf 18271888 19948505)) (.spT (.lf 16535200 16535200) (.lf 18183275 19859893))) (.spC (.lf 27850631 30352309) (.lf 27850631 30352309)))) (.spC (.spT (.spC (.spT (.lf 16449488 16449488) (.lf 18112392 19775846)) (.spT (.lf 16365044 16365044) (.lf 18041916 19687751))) (.spC (.lf 27688088 30243486) (.lf 27688088 30243486))) (.spT (.spC (.spT (.lf 16281839 16281839) (.lf 17962797 19604389)) (.spT (.lf 16199848 16199848) (.lf 17892767 19516851))) (.spC (.lf 27512932 30132003) (.lf 27512932 30132003))))) (.spC (.spC (.spT (.spC (.spT (.lf 16119043 16119043) (.lf 17821390 19432147)) (.spT (.lf 16039399 16039399) (.lf 17743454 19345551))) (.spC (.lf 27352170 29968126) (.lf 27352170 29968126))) (.spT (.spC (.spT (.lf 15960892 15960892) (.lf 17665686 19269242)) (.spT (.lf 15883498 15883498) (.lf 17596747 19183068))) (.spC (.lf 27219005 29788396) (.lf 27219005 29788396)))) (.spC (.spT (.spC (.spT (.lf 15807193 15807193) (.lf 17534664 19113218)) (.spT (.lf 15731954 15731954) (.lf 17457982 19036536))) (.spC (.lf 27221160 29689228) (.lf 27221160 29689228))) (.spT (.spC (.spT (.lf 15657760 15657760) (.lf 17389957 18960068)) (.spT (.lf 15584589 15584589) (.lf 17339109 18892271))) (.spC (.lf 27075451 29530314) (.lf 27075451 29530314)))))) = true) :=
  ⟨c4_B1b_sub_44, c4_B1b_sub_45, c4_B1b_sub_46, c4_B1b_sub_47, c4_B1b_bot_s0_4, c4_B1b_sub_49⟩

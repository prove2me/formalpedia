-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P02_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:46.252409+00:00
-- url     : https://prove2.me/submissions/7ff721ec-6d0c-4896-97b0-01ad59d8a1be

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_59_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10895878 10895878) (.lf 10769456 13169441)) (.spT (.lf 10882246 10882246) (.lf 10758939 13153665))) (.lf 17815680 17815680)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10868670 10868670) (.lf 10743214 13136655)) (.spT (.lf 10855147 10855147) (.lf 10737966 13120910))) (.lf 17787319 17787319)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 22810953 27977509) (.lf 22810953 27977509)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10841679 10841679) (.lf 10721664 13105326)) (.spT (.lf 10828264 10828264) (.lf 10711193 13089620))) (.lf 17759222 17759222)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p4 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10814903 10814903) (.lf 10700672 13071972)) (.spT (.lf 10801595 10801595) (.lf 10690212 13056282))) (.lf 17731386 17731386)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p5 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 22766444 27895634) (.spT (.lf 23269901 23269901) (.lf 22833143 27917867))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p6 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10788340 10788340) (.lf 10681264 13043566)) (.spT (.lf 10775138 10775138) (.lf 10665655 13027958))) (.lf 17703809 17703809)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p7 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10761987 10761987) (.lf 10660523 13011129)) (.spT (.lf 10748889 10748889) (.lf 10644945 12995551))) (.lf 17676488 17676488)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p8 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 22710938 27811045) (.spT (.lf 23213332 23213332) (.lf 22777474 27833224))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p9 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10735843 10735843) (.lf 10638793 12982900)) (.spT (.lf 10722847 10722847) (.lf 10628383 12962081))) (.lf 17649419 17649419)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p10 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10709903 10709903) (.lf 10618990 12952849)) (.spT (.lf 10697010 10697010) (.lf 10608640 12937325))) (.lf 17622600 17622600)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_59_p11 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23185483 23185483) (.lf 22773106 27799681)) (.spT (.lf 23157920 23157920) (.lf 22750845 27777420))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_59 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10895878 10895878) (.lf 10769456 13169441)) (.spT (.lf 10882246 10882246) (.lf 10758939 13153665))) (.lf 17815680 17815680)) (.spT (.spC (.spT (.lf 10868670 10868670) (.lf 10743214 13136655)) (.spT (.lf 10855147 10855147) (.lf 10737966 13120910))) (.lf 17787319 17787319))) (.spC (.lf 22810953 27977509) (.lf 22810953 27977509))) (.spT (.spC (.spT (.spC (.spT (.lf 10841679 10841679) (.lf 10721664 13105326)) (.spT (.lf 10828264 10828264) (.lf 10711193 13089620))) (.lf 17759222 17759222)) (.spT (.spC (.spT (.lf 10814903 10814903) (.lf 10700672 13071972)) (.spT (.lf 10801595 10801595) (.lf 10690212 13056282))) (.lf 17731386 17731386))) (.spC (.lf 22766444 27895634) (.spT (.lf 23269901 23269901) (.lf 22833143 27917867))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10788340 10788340) (.lf 10681264 13043566)) (.spT (.lf 10775138 10775138) (.lf 10665655 13027958))) (.lf 17703809 17703809)) (.spT (.spC (.spT (.lf 10761987 10761987) (.lf 10660523 13011129)) (.spT (.lf 10748889 10748889) (.lf 10644945 12995551))) (.lf 17676488 17676488))) (.spC (.lf 22710938 27811045) (.spT (.lf 23213332 23213332) (.lf 22777474 27833224)))) (.spT (.spC (.spT (.spC (.spT (.lf 10735843 10735843) (.lf 10638793 12982900)) (.spT (.lf 10722847 10722847) (.lf 10628383 12962081))) (.lf 17649419 17649419)) (.spT (.spC (.spT (.lf 10709903 10709903) (.lf 10618990 12952849)) (.spT (.lf 10697010 10697010) (.lf 10608640 12937325))) (.lf 17622600 17622600))) (.spC (.spT (.lf 23185483 23185483) (.lf 22773106 27799681)) (.spT (.lf 23157920 23157920) (.lf 22750845 27777420)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩) (by decide +kernel) c4_B4_sub_59_p0 c4_B4_sub_59_p1) c4_B4_sub_59_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩) (by decide +kernel) c4_B4_sub_59_p3 c4_B4_sub_59_p4) c4_B4_sub_59_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) c4_B4_sub_59_p6 c4_B4_sub_59_p7) c4_B4_sub_59_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) c4_B4_sub_59_p9 c4_B4_sub_59_p10) c4_B4_sub_59_p11)))

private theorem c4_B4_sub_60_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46487409 46487409) (.lf 46460324 57418638)) (.spT (.lf 46325347 46325347) (.lf 46279192 57214864))) (.spT (.lf 46087253 46087253) (.lf 46053703 56989442))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_60_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 45778818 45778818) (.lf 45719889 56633357)) (.spT (.lf 45480284 45480284) (.lf 45342405 56211464))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_60_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45191228 45191228) (.lf 45075954 55943469)) (.spT (.lf 44911250 44911250) (.lf 44768418 55635933))) (.spC (.spT (.lf 44639971 44639971) (.lf 44507706 55375050)) (.spT (.lf 44377036 44377036) (.lf 44248437 55115782)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_60_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44122106 44122106) (.lf 43881408 54683180)) (.spT (.lf 43874862 43874862) (.lf 43646291 54469438))) (.spC (.spT (.lf 43635002 43635002) (.lf 43286694 54025088)) (.spT (.lf 43402240 43402240) (.lf 43054763 53793158)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_60_p4 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43176303 43176303) (.lf 42801717 53539579)) (.spT (.lf 42956935 42956935) (.lf 42447467 53101977))) (.spC (.spT (.lf 42743888 42743888) (.lf 42345297 53083160)) (.spT (.lf 42536932 42536932) (.lf 42056392 52752982)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_60_p5 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42335845 42335845) (.lf 41857007 52557846)) (.spT (.lf 42140415 42140415) (.lf 41571155 52231157))) (.spC (.spT (.lf 41950443 41950443) (.lf 41511235 52252514)) (.spT (.lf 41765737 41765737) (.lf 41229120 51930097)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_60_p6 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41586115 41586115) (.lf 40987490 51647544)) (.spT (.lf 41411404 41411404) (.lf 40867409 51587503))) (.spC (.spT (.lf 41241437 41241437) (.lf 40629265 51329462)) (.spT (.lf 41076056 41076056) (.lf 40392129 51052804)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_60_p7 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40915109 40915109) (.lf 40220130 50878653)) (.spT (.lf 40758453 40758453) (.lf 40043726 50721849))) (.spC (.spT (.lf 40605949 40605949) (.lf 39926838 50546217)) (.spT (.lf 40457465 40457465) (.lf 39810092 50351642)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_60_p8 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40312873 40312873) (.lf 39674133 50138114)) (.spT (.lf 40172053 40172053) (.lf 39577319 49963850))) (.spC (.spT (.lf 40034888 40034888) (.lf 39461821 49771278)) (.spT (.lf 39901266 39901266) (.lf 39346323 49578781)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_60 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 46487409 46487409) (.lf 46460324 57418638)) (.spT (.lf 46325347 46325347) (.lf 46279192 57214864))) (.spT (.lf 46087253 46087253) (.lf 46053703 56989442))) (.spC (.spT (.lf 45778818 45778818) (.lf 45719889 56633357)) (.spT (.lf 45480284 45480284) (.lf 45342405 56211464)))) (.spC (.spC (.spT (.lf 45191228 45191228) (.lf 45075954 55943469)) (.spT (.lf 44911250 44911250) (.lf 44768418 55635933))) (.spC (.spT (.lf 44639971 44639971) (.lf 44507706 55375050)) (.spT (.lf 44377036 44377036) (.lf 44248437 55115782))))) (.spC (.spC (.spC (.spT (.lf 44122106 44122106) (.lf 43881408 54683180)) (.spT (.lf 43874862 43874862) (.lf 43646291 54469438))) (.spC (.spT (.lf 43635002 43635002) (.lf 43286694 54025088)) (.spT (.lf 43402240 43402240) (.lf 43054763 53793158)))) (.spC (.spC (.spT (.lf 43176303 43176303) (.lf 42801717 53539579)) (.spT (.lf 42956935 42956935) (.lf 42447467 53101977))) (.spC (.spT (.lf 42743888 42743888) (.lf 42345297 53083160)) (.spT (.lf 42536932 42536932) (.lf 42056392 52752982)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42335845 42335845) (.lf 41857007 52557846)) (.spT (.lf 42140415 42140415) (.lf 41571155 52231157))) (.spC (.spT (.lf 41950443 41950443) (.lf 41511235 52252514)) (.spT (.lf 41765737 41765737) (.lf 41229120 51930097)))) (.spC (.spC (.spT (.lf 41586115 41586115) (.lf 40987490 51647544)) (.spT (.lf 41411404 41411404) (.lf 40867409 51587503))) (.spC (.spT (.lf 41241437 41241437) (.lf 40629265 51329462)) (.spT (.lf 41076056 41076056) (.lf 40392129 51052804))))) (.spC (.spC (.spC (.spT (.lf 40915109 40915109) (.lf 40220130 50878653)) (.spT (.lf 40758453 40758453) (.lf 40043726 50721849))) (.spC (.spT (.lf 40605949 40605949) (.lf 39926838 50546217)) (.spT (.lf 40457465 40457465) (.lf 39810092 50351642)))) (.spC (.spC (.spT (.lf 40312873 40312873) (.lf 39674133 50138114)) (.spT (.lf 40172053 40172053) (.lf 39577319 49963850))) (.spC (.spT (.lf 40034888 40034888) (.lf 39461821 49771278)) (.spT (.lf 39901266 39901266) (.lf 39346323 49578781))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B4_sub_60_p0 c4_B4_sub_60_p1) c4_B4_sub_60_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B4_sub_60_p3 c4_B4_sub_60_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B4_sub_60_p5 c4_B4_sub_60_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B4_sub_60_p7 c4_B4_sub_60_p8)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10895878 10895878) (.lf 10769456 13169441)) (.spT (.lf 10882246 10882246) (.lf 10758939 13153665))) (.lf 17815680 17815680)) (.spT (.spC (.spT (.lf 10868670 10868670) (.lf 10743214 13136655)) (.spT (.lf 10855147 10855147) (.lf 10737966 13120910))) (.lf 17787319 17787319))) (.spC (.lf 22810953 27977509) (.lf 22810953 27977509))) (.spT (.spC (.spT (.spC (.spT (.lf 10841679 10841679) (.lf 10721664 13105326)) (.spT (.lf 10828264 10828264) (.lf 10711193 13089620))) (.lf 17759222 17759222)) (.spT (.spC (.spT (.lf 10814903 10814903) (.lf 10700672 13071972)) (.spT (.lf 10801595 10801595) (.lf 10690212 13056282))) (.lf 17731386 17731386))) (.spC (.lf 22766444 27895634) (.spT (.lf 23269901 23269901) (.lf 22833143 27917867))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10788340 10788340) (.lf 10681264 13043566)) (.spT (.lf 10775138 10775138) (.lf 10665655 13027958))) (.lf 17703809 17703809)) (.spT (.spC (.spT (.lf 10761987 10761987) (.lf 10660523 13011129)) (.spT (.lf 10748889 10748889) (.lf 10644945 12995551))) (.lf 17676488 17676488))) (.spC (.lf 22710938 27811045) (.spT (.lf 23213332 23213332) (.lf 22777474 27833224)))) (.spT (.spC (.spT (.spC (.spT (.lf 10735843 10735843) (.lf 10638793 12982900)) (.spT (.lf 10722847 10722847) (.lf 10628383 12962081))) (.lf 17649419 17649419)) (.spT (.spC (.spT (.lf 10709903 10709903) (.lf 10618990 12952849)) (.spT (.lf 10697010 10697010) (.lf 10608640 12937325))) (.lf 17622600 17622600))) (.spC (.spT (.lf 23185483 23185483) (.lf 22773106 27799681)) (.spT (.lf 23157920 23157920) (.lf 22750845 27777420)))))) = true) ∧
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 46487409 46487409) (.lf 46460324 57418638)) (.spT (.lf 46325347 46325347) (.lf 46279192 57214864))) (.spT (.lf 46087253 46087253) (.lf 46053703 56989442))) (.spC (.spT (.lf 45778818 45778818) (.lf 45719889 56633357)) (.spT (.lf 45480284 45480284) (.lf 45342405 56211464)))) (.spC (.spC (.spT (.lf 45191228 45191228) (.lf 45075954 55943469)) (.spT (.lf 44911250 44911250) (.lf 44768418 55635933))) (.spC (.spT (.lf 44639971 44639971) (.lf 44507706 55375050)) (.spT (.lf 44377036 44377036) (.lf 44248437 55115782))))) (.spC (.spC (.spC (.spT (.lf 44122106 44122106) (.lf 43881408 54683180)) (.spT (.lf 43874862 43874862) (.lf 43646291 54469438))) (.spC (.spT (.lf 43635002 43635002) (.lf 43286694 54025088)) (.spT (.lf 43402240 43402240) (.lf 43054763 53793158)))) (.spC (.spC (.spT (.lf 43176303 43176303) (.lf 42801717 53539579)) (.spT (.lf 42956935 42956935) (.lf 42447467 53101977))) (.spC (.spT (.lf 42743888 42743888) (.lf 42345297 53083160)) (.spT (.lf 42536932 42536932) (.lf 42056392 52752982)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42335845 42335845) (.lf 41857007 52557846)) (.spT (.lf 42140415 42140415) (.lf 41571155 52231157))) (.spC (.spT (.lf 41950443 41950443) (.lf 41511235 52252514)) (.spT (.lf 41765737 41765737) (.lf 41229120 51930097)))) (.spC (.spC (.spT (.lf 41586115 41586115) (.lf 40987490 51647544)) (.spT (.lf 41411404 41411404) (.lf 40867409 51587503))) (.spC (.spT (.lf 41241437 41241437) (.lf 40629265 51329462)) (.spT (.lf 41076056 41076056) (.lf 40392129 51052804))))) (.spC (.spC (.spC (.spT (.lf 40915109 40915109) (.lf 40220130 50878653)) (.spT (.lf 40758453 40758453) (.lf 40043726 50721849))) (.spC (.spT (.lf 40605949 40605949) (.lf 39926838 50546217)) (.spT (.lf 40457465 40457465) (.lf 39810092 50351642)))) (.spC (.spC (.spT (.lf 40312873 40312873) (.lf 39674133 50138114)) (.spT (.lf 40172053 40172053) (.lf 39577319 49963850))) (.spC (.spT (.lf 40034888 40034888) (.lf 39461821 49771278)) (.spT (.lf 39901266 39901266) (.lf 39346323 49578781))))))) = true) :=
  ⟨c4_B4_sub_59, c4_B4_sub_60⟩

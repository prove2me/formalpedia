-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:21:18.208326+00:00
-- url     : https://prove2.me/submissions/294d4ca6-a709-4e14-a812-7aa38c063534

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

private theorem c4_B0b_sub_64_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210625866508772056683715231744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13356010 13356010) (.lf 14513790 14710651)) (.spT (.lf 13323885 13323885) (.lf 14485470 14675252))) (.lf 19610327 19610327)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210625866508772056683715231744, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13291965 13291965) (.lf 14450153 14647172)) (.spT (.lf 13260247 13260247) (.lf 14421944 14611911))) (.lf 19553702 19553702)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24626651 24626651) (.lf 26914505 27346304)) (.spT (.lf 24575799 24575799) (.lf 26875118 27306917))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210664552134999724817305829376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13228729 13228729) (.lf 14393182 14583908)) (.spT (.lf 13197409 13197409) (.lf 14365125 14555852))) (.lf 19497861 19497861)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210664552134999724817305829376, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13166286 13166286) (.lf 14330244 14519925)) (.spT (.lf 13135358 13135358) (.lf 14295293 14491963))) (.lf 19442790 19442790)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24525715 24525715) (.lf 26835603 27266952)) (.spT (.lf 24476384 24476384) (.lf 26783343 27214691))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210703237761227392950896427008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13104623 13104623) (.lf 14262481 14462820)) (.spT (.lf 13074079 13074079) (.lf 14241629 14428067))) (.lf 19388474 19388474)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210703237761227392950896427008, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13043724 13043724) (.lf 14206900 14400424)) (.spT (.lf 13013557 13013557) (.lf 14186120 14372717))) (.lf 19334899 19334899)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24427792 24427792) (.lf 26730979 27166631)) (.spT (.lf 24379925 24379925) (.lf 26678923 27114575))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210741923387455061084487024640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12983576 12983576) (.lf 14153474 14338739)) (.spT (.lf 12953778 12953778) (.lf 14119038 14311189))) (.lf 19282051 19282051)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210741923387455061084487024640, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12924164 12924164) (.lf 14091407 14277486)) (.spT (.lf 12894729 12894729) (.lf 14063939 14250017))) (.lf 19229916 19229916)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_64_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24332768 24332768) (.lf 26652641 27061819)) (.spT (.lf 24286309 24286309) (.lf 26600838 27035917))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_64 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13356010 13356010) (.lf 14513790 14710651)) (.spT (.lf 13323885 13323885) (.lf 14485470 14675252))) (.lf 19610327 19610327)) (.spT (.spC (.spT (.lf 13291965 13291965) (.lf 14450153 14647172)) (.spT (.lf 13260247 13260247) (.lf 14421944 14611911))) (.lf 19553702 19553702))) (.spC (.spT (.lf 24626651 24626651) (.lf 26914505 27346304)) (.spT (.lf 24575799 24575799) (.lf 26875118 27306917)))) (.spT (.spC (.spT (.spC (.spT (.lf 13228729 13228729) (.lf 14393182 14583908)) (.spT (.lf 13197409 13197409) (.lf 14365125 14555852))) (.lf 19497861 19497861)) (.spT (.spC (.spT (.lf 13166286 13166286) (.lf 14330244 14519925)) (.spT (.lf 13135358 13135358) (.lf 14295293 14491963))) (.lf 19442790 19442790))) (.spC (.spT (.lf 24525715 24525715) (.lf 26835603 27266952)) (.spT (.lf 24476384 24476384) (.lf 26783343 27214691))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13104623 13104623) (.lf 14262481 14462820)) (.spT (.lf 13074079 13074079) (.lf 14241629 14428067))) (.lf 19388474 19388474)) (.spT (.spC (.spT (.lf 13043724 13043724) (.lf 14206900 14400424)) (.spT (.lf 13013557 13013557) (.lf 14186120 14372717))) (.lf 19334899 19334899))) (.spC (.spT (.lf 24427792 24427792) (.lf 26730979 27166631)) (.spT (.lf 24379925 24379925) (.lf 26678923 27114575)))) (.spT (.spC (.spT (.spC (.spT (.lf 12983576 12983576) (.lf 14153474 14338739)) (.spT (.lf 12953778 12953778) (.lf 14119038 14311189))) (.lf 19282051 19282051)) (.spT (.spC (.spT (.lf 12924164 12924164) (.lf 14091407 14277486)) (.spT (.lf 12894729 12894729) (.lf 14063939 14250017))) (.lf 19229916 19229916))) (.spC (.spT (.lf 24332768 24332768) (.lf 26652641 27061819)) (.spT (.lf 24286309 24286309) (.lf 26600838 27035917)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210625866508772056683715231744, 0, true⟩) (by decide +kernel) c4_B0b_sub_64_p0 c4_B0b_sub_64_p1) c4_B0b_sub_64_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210664552134999724817305829376, 0, true⟩) (by decide +kernel) c4_B0b_sub_64_p3 c4_B0b_sub_64_p4) c4_B0b_sub_64_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210703237761227392950896427008, 0, true⟩) (by decide +kernel) c4_B0b_sub_64_p6 c4_B0b_sub_64_p7) c4_B0b_sub_64_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210741923387455061084487024640, 0, true⟩) (by decide +kernel) c4_B0b_sub_64_p9 c4_B0b_sub_64_p10) c4_B0b_sub_64_p11)))

private theorem c4_B0b_sub_65_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210780609013682729218077622272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12865474 12865474) (.lf 14039982 14227454)) (.spT (.lf 12836397 12836397) (.lf 14005772 14193244))) (.lf 19178481 19178481)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210780609013682729218077622272, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12807495 12807495) (.lf 13978380 14167235)) (.spT (.lf 12778767 12778767) (.lf 13951105 14139960))) (.lf 19127734 19127734)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24240535 24240535) (.lf 26558271 26974087)) (.spT (.lf 24195433 24195433) (.lf 26519349 26935164))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12750213 12750213) (.lf 13929219 14110614)) (.spT (.lf 12721829 12721829) (.lf 13895229 14076624))) (.lf 19077661 19077661)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12693614 12693614) (.lf 13870011 14050306)) (.spT (.lf 12665568 12665568) (.lf 13842948 14023243))) (.lf 19028250 19028250)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24150990 24150990) (.lf 26467578 26895832)) (.spT (.lf 24107194 24107194) (.lf 26441756 26857099))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12637689 12637689) (.lf 13819334 13996473)) (.spT (.lf 12609974 12609974) (.lf 13792369 13969509))) (.lf 18979491 18979491)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12582423 12582423) (.lf 13767301 13945829)) (.spT (.lf 12555034 12555034) (.lf 13740477 13919006))) (.lf 18931370 18931370)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24064035 24064035) (.lf 26402921 26820402)) (.spT (.lf 24021499 24021499) (.lf 26364320 26768935))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12527806 12527806) (.lf 13706947 13892675)) (.spT (.lf 12500737 12500737) (.lf 13686888 13865930))) (.lf 18883876 18883876)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12473826 12473826) (.lf 13660211 13839384)) (.spT (.lf 12447071 12447071) (.lf 13633557 13812730))) (.lf 18836999 18836999)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_65_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23979576 23979576) (.lf 26318958 26736042)) (.spT (.lf 23938255 23938255) (.lf 26280405 26697489))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_65 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12865474 12865474) (.lf 14039982 14227454)) (.spT (.lf 12836397 12836397) (.lf 14005772 14193244))) (.lf 19178481 19178481)) (.spT (.spC (.spT (.lf 12807495 12807495) (.lf 13978380 14167235)) (.spT (.lf 12778767 12778767) (.lf 13951105 14139960))) (.lf 19127734 19127734))) (.spC (.spT (.lf 24240535 24240535) (.lf 26558271 26974087)) (.spT (.lf 24195433 24195433) (.lf 26519349 26935164)))) (.spT (.spC (.spT (.spC (.spT (.lf 12750213 12750213) (.lf 13929219 14110614)) (.spT (.lf 12721829 12721829) (.lf 13895229 14076624))) (.lf 19077661 19077661)) (.spT (.spC (.spT (.lf 12693614 12693614) (.lf 13870011 14050306)) (.spT (.lf 12665568 12665568) (.lf 13842948 14023243))) (.lf 19028250 19028250))) (.spC (.spT (.lf 24150990 24150990) (.lf 26467578 26895832)) (.spT (.lf 24107194 24107194) (.lf 26441756 26857099))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12637689 12637689) (.lf 13819334 13996473)) (.spT (.lf 12609974 12609974) (.lf 13792369 13969509))) (.lf 18979491 18979491)) (.spT (.spC (.spT (.lf 12582423 12582423) (.lf 13767301 13945829)) (.spT (.lf 12555034 12555034) (.lf 13740477 13919006))) (.lf 18931370 18931370))) (.spC (.spT (.lf 24064035 24064035) (.lf 26402921 26820402)) (.spT (.lf 24021499 24021499) (.lf 26364320 26768935)))) (.spT (.spC (.spT (.spC (.spT (.lf 12527806 12527806) (.lf 13706947 13892675)) (.spT (.lf 12500737 12500737) (.lf 13686888 13865930))) (.lf 18883876 18883876)) (.spT (.spC (.spT (.lf 12473826 12473826) (.lf 13660211 13839384)) (.spT (.lf 12447071 12447071) (.lf 13633557 13812730))) (.lf 18836999 18836999))) (.spC (.spT (.lf 23979576 23979576) (.lf 26318958 26736042)) (.spT (.lf 23938255 23938255) (.lf 26280405 26697489)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210780609013682729218077622272, 0, true⟩) (by decide +kernel) c4_B0b_sub_65_p0 c4_B0b_sub_65_p1) c4_B0b_sub_65_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩) (by decide +kernel) c4_B0b_sub_65_p3 c4_B0b_sub_65_p4) c4_B0b_sub_65_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩) (by decide +kernel) c4_B0b_sub_65_p6 c4_B0b_sub_65_p7) c4_B0b_sub_65_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩) (by decide +kernel) c4_B0b_sub_65_p9 c4_B0b_sub_65_p10) c4_B0b_sub_65_p11)))

private theorem c4_B0b_sub_66_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12420472 12420472) (.lf 13610270 13788147)) (.spT (.lf 12394027 12394027) (.lf 13583817 13761693))) (.lf 18790727 18790727)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12367734 12367734) (.lf 13557208 13735201)) (.spT (.lf 12341592 12341592) (.lf 13530832 13708825))) (.lf 18745050 18745050)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23897525 23897525) (.lf 26242269 26658707)) (.spT (.lf 23857376 23857376) (.lf 26216667 26620304))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12315600 12315600) (.lf 13509328 13681240)) (.spT (.lf 12289756 12289756) (.lf 13476458 13654945))) (.lf 18699958 18699958)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12264060 12264060) (.lf 13456688 13634005)) (.spT (.lf 12238510 12238510) (.lf 13430457 13607774))) (.lf 18655440 18655440)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23817797 23817797) (.lf 26171255 26574560)) (.spT (.lf 23778779 23778779) (.lf 26145672 26536186))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12213104 12213104) (.lf 13409013 13585603)) (.spT (.lf 12187843 12187843) (.lf 13382875 13552930))) (.lf 18611486 18611486)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12162723 12162723) (.lf 13363271 13532183)) (.spT (.lf 12137745 12137745) (.lf 13337196 13506108))) (.lf 18568088 18568088)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23740311 23740311) (.lf 26094705 26500103)) (.spT (.lf 23702385 23702385) (.lf 26069222 26474620))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12112907 12112907) (.lf 13309314 13476525)) (.spT (.lf 12088207 12088207) (.lf 13283319 13450530))) (.lf 18525234 18525234)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12063645 12063645) (.lf 13258943 13436461)) (.spT (.lf 12039220 12039220) (.lf 13239540 13410590))) (.lf 18482917 18482917)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_66_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23664990 23664990) (.lf 26043739 26438820)) (.spT (.lf 23628119 23628119) (.lf 26005663 26400744))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_66 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12420472 12420472) (.lf 13610270 13788147)) (.spT (.lf 12394027 12394027) (.lf 13583817 13761693))) (.lf 18790727 18790727)) (.spT (.spC (.spT (.lf 12367734 12367734) (.lf 13557208 13735201)) (.spT (.lf 12341592 12341592) (.lf 13530832 13708825))) (.lf 18745050 18745050))) (.spC (.spT (.lf 23897525 23897525) (.lf 26242269 26658707)) (.spT (.lf 23857376 23857376) (.lf 26216667 26620304)))) (.spT (.spC (.spT (.spC (.spT (.lf 12315600 12315600) (.lf 13509328 13681240)) (.spT (.lf 12289756 12289756) (.lf 13476458 13654945))) (.lf 18699958 18699958)) (.spT (.spC (.spT (.lf 12264060 12264060) (.lf 13456688 13634005)) (.spT (.lf 12238510 12238510) (.lf 13430457 13607774))) (.lf 18655440 18655440))) (.spC (.spT (.lf 23817797 23817797) (.lf 26171255 26574560)) (.spT (.lf 23778779 23778779) (.lf 26145672 26536186))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12213104 12213104) (.lf 13409013 13585603)) (.spT (.lf 12187843 12187843) (.lf 13382875 13552930))) (.lf 18611486 18611486)) (.spT (.spC (.spT (.lf 12162723 12162723) (.lf 13363271 13532183)) (.spT (.lf 12137745 12137745) (.lf 13337196 13506108))) (.lf 18568088 18568088))) (.spC (.spT (.lf 23740311 23740311) (.lf 26094705 26500103)) (.spT (.lf 23702385 23702385) (.lf 26069222 26474620)))) (.spT (.spC (.spT (.spC (.spT (.lf 12112907 12112907) (.lf 13309314 13476525)) (.spT (.lf 12088207 12088207) (.lf 13283319 13450530))) (.lf 18525234 18525234)) (.spT (.spC (.spT (.lf 12063645 12063645) (.lf 13258943 13436461)) (.spT (.lf 12039220 12039220) (.lf 13239540 13410590))) (.lf 18482917 18482917))) (.spC (.spT (.lf 23664990 23664990) (.lf 26043739 26438820)) (.spT (.lf 23628119 23628119) (.lf 26005663 26400744)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩) (by decide +kernel) c4_B0b_sub_66_p0 c4_B0b_sub_66_p1) c4_B0b_sub_66_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩) (by decide +kernel) c4_B0b_sub_66_p3 c4_B0b_sub_66_p4) c4_B0b_sub_66_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩) (by decide +kernel) c4_B0b_sub_66_p6 c4_B0b_sub_66_p7) c4_B0b_sub_66_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩) (by decide +kernel) c4_B0b_sub_66_p9 c4_B0b_sub_66_p10) c4_B0b_sub_66_p11)))

private theorem c4_B0b_sub_67_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12014930 12014930) (.lf 13220270 13385029)) (.spT (.lf 11990774 11990774) (.lf 13194475 13365683))) (.lf 18441127 18441127)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11966751 11966751) (.lf 13170105 13338765)) (.spT (.lf 11942860 11942860) (.lf 13150851 13319510))) (.lf 18242507 18504680)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23591761 23591761) (.lf 25973280 26364941)) (.spT (.lf 23555909 23555909) (.lf 25935234 26326894))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11919100 11919100) (.lf 13123293 13288676)) (.spT (.lf 11895470 11895470) (.lf 13104097 13269481))) (.spC (.lf 18247761 18512770) (.lf 18247761 18512770))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11871969 11871969) (.lf 13078503 13243999)) (.spT (.lf 11848595 11848595) (.lf 13052984 13218480))) (.spC (.lf 18194353 18520238) (.lf 18308845 18308845))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23520553 23520553) (.lf 25897317 26301295)) (.spT (.lf 23485686 23485686) (.lf 25872039 26263378))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11825349 11825349) (.lf 13031851 13200274)) (.spT (.lf 11802228 11802228) (.lf 13006398 13174821))) (.spC (.lf 18147157 18475552) (.lf 18269199 18269199))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11779231 11779231) (.lf 12989878 13150971)) (.spT (.lf 11756358 11756358) (.lf 12964605 13132017))) (.spC (.lf 18102917 18423415) (.lf 18102917 18352700))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23451299 23451299) (.lf 25846631 26232852)) (.spT (.lf 23417385 23417385) (.lf 25821439 26195064))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11733608 11733608) (.lf 12954029 13115538)) (.spT (.lf 11710980 11710980) (.lf 12928826 13090336))) (.spC (.lf 18052958 18373432) (.spT (.lf 16895275 16895275) (.lf 18070587 18311727)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11688472 11688472) (.lf 14281956 14281956)) (.spT (.lf 11666084 11666084) (.lf 14260902 14260902))) (.spC (.spT (.lf 16875439 16875439) (.lf 18052893 18293931)) (.spT (.lf 16855720 16855720) (.lf 18026513 18276344)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_67_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23383935 23383935) (.lf 25773689 26169470)) (.spT (.lf 23350942 23350942) (.lf 28539244 28539244))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_67 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12014930 12014930) (.lf 13220270 13385029)) (.spT (.lf 11990774 11990774) (.lf 13194475 13365683))) (.lf 18441127 18441127)) (.spT (.spC (.spT (.lf 11966751 11966751) (.lf 13170105 13338765)) (.spT (.lf 11942860 11942860) (.lf 13150851 13319510))) (.lf 18242507 18504680))) (.spC (.spT (.lf 23591761 23591761) (.lf 25973280 26364941)) (.spT (.lf 23555909 23555909) (.lf 25935234 26326894)))) (.spT (.spC (.spT (.spC (.spT (.lf 11919100 11919100) (.lf 13123293 13288676)) (.spT (.lf 11895470 11895470) (.lf 13104097 13269481))) (.spC (.lf 18247761 18512770) (.lf 18247761 18512770))) (.spT (.spC (.spT (.lf 11871969 11871969) (.lf 13078503 13243999)) (.spT (.lf 11848595 11848595) (.lf 13052984 13218480))) (.spC (.lf 18194353 18520238) (.lf 18308845 18308845)))) (.spC (.spT (.lf 23520553 23520553) (.lf 25897317 26301295)) (.spT (.lf 23485686 23485686) (.lf 25872039 26263378))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11825349 11825349) (.lf 13031851 13200274)) (.spT (.lf 11802228 11802228) (.lf 13006398 13174821))) (.spC (.lf 18147157 18475552) (.lf 18269199 18269199))) (.spT (.spC (.spT (.lf 11779231 11779231) (.lf 12989878 13150971)) (.spT (.lf 11756358 11756358) (.lf 12964605 13132017))) (.spC (.lf 18102917 18423415) (.lf 18102917 18352700)))) (.spC (.spT (.lf 23451299 23451299) (.lf 25846631 26232852)) (.spT (.lf 23417385 23417385) (.lf 25821439 26195064)))) (.spT (.spC (.spT (.spC (.spT (.lf 11733608 11733608) (.lf 12954029 13115538)) (.spT (.lf 11710980 11710980) (.lf 12928826 13090336))) (.spC (.lf 18052958 18373432) (.spT (.lf 16895275 16895275) (.lf 18070587 18311727)))) (.spT (.spC (.spT (.lf 11688472 11688472) (.lf 14281956 14281956)) (.spT (.lf 11666084 11666084) (.lf 14260902 14260902))) (.spC (.spT (.lf 16875439 16875439) (.lf 18052893 18293931)) (.spT (.lf 16855720 16855720) (.lf 18026513 18276344))))) (.spC (.spT (.lf 23383935 23383935) (.lf 25773689 26169470)) (.spT (.lf 23350942 23350942) (.lf 28539244 28539244)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩) (by decide +kernel) c4_B0b_sub_67_p0 c4_B0b_sub_67_p1) c4_B0b_sub_67_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩) (by decide +kernel) c4_B0b_sub_67_p3 c4_B0b_sub_67_p4) c4_B0b_sub_67_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩) (by decide +kernel) c4_B0b_sub_67_p6 c4_B0b_sub_67_p7) c4_B0b_sub_67_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩) (by decide +kernel) c4_B0b_sub_67_p9 c4_B0b_sub_67_p10) c4_B0b_sub_67_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13356010 13356010) (.lf 14513790 14710651)) (.spT (.lf 13323885 13323885) (.lf 14485470 14675252))) (.lf 19610327 19610327)) (.spT (.spC (.spT (.lf 13291965 13291965) (.lf 14450153 14647172)) (.spT (.lf 13260247 13260247) (.lf 14421944 14611911))) (.lf 19553702 19553702))) (.spC (.spT (.lf 24626651 24626651) (.lf 26914505 27346304)) (.spT (.lf 24575799 24575799) (.lf 26875118 27306917)))) (.spT (.spC (.spT (.spC (.spT (.lf 13228729 13228729) (.lf 14393182 14583908)) (.spT (.lf 13197409 13197409) (.lf 14365125 14555852))) (.lf 19497861 19497861)) (.spT (.spC (.spT (.lf 13166286 13166286) (.lf 14330244 14519925)) (.spT (.lf 13135358 13135358) (.lf 14295293 14491963))) (.lf 19442790 19442790))) (.spC (.spT (.lf 24525715 24525715) (.lf 26835603 27266952)) (.spT (.lf 24476384 24476384) (.lf 26783343 27214691))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13104623 13104623) (.lf 14262481 14462820)) (.spT (.lf 13074079 13074079) (.lf 14241629 14428067))) (.lf 19388474 19388474)) (.spT (.spC (.spT (.lf 13043724 13043724) (.lf 14206900 14400424)) (.spT (.lf 13013557 13013557) (.lf 14186120 14372717))) (.lf 19334899 19334899))) (.spC (.spT (.lf 24427792 24427792) (.lf 26730979 27166631)) (.spT (.lf 24379925 24379925) (.lf 26678923 27114575)))) (.spT (.spC (.spT (.spC (.spT (.lf 12983576 12983576) (.lf 14153474 14338739)) (.spT (.lf 12953778 12953778) (.lf 14119038 14311189))) (.lf 19282051 19282051)) (.spT (.spC (.spT (.lf 12924164 12924164) (.lf 14091407 14277486)) (.spT (.lf 12894729 12894729) (.lf 14063939 14250017))) (.lf 19229916 19229916))) (.spC (.spT (.lf 24332768 24332768) (.lf 26652641 27061819)) (.spT (.lf 24286309 24286309) (.lf 26600838 27035917)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12865474 12865474) (.lf 14039982 14227454)) (.spT (.lf 12836397 12836397) (.lf 14005772 14193244))) (.lf 19178481 19178481)) (.spT (.spC (.spT (.lf 12807495 12807495) (.lf 13978380 14167235)) (.spT (.lf 12778767 12778767) (.lf 13951105 14139960))) (.lf 19127734 19127734))) (.spC (.spT (.lf 24240535 24240535) (.lf 26558271 26974087)) (.spT (.lf 24195433 24195433) (.lf 26519349 26935164)))) (.spT (.spC (.spT (.spC (.spT (.lf 12750213 12750213) (.lf 13929219 14110614)) (.spT (.lf 12721829 12721829) (.lf 13895229 14076624))) (.lf 19077661 19077661)) (.spT (.spC (.spT (.lf 12693614 12693614) (.lf 13870011 14050306)) (.spT (.lf 12665568 12665568) (.lf 13842948 14023243))) (.lf 19028250 19028250))) (.spC (.spT (.lf 24150990 24150990) (.lf 26467578 26895832)) (.spT (.lf 24107194 24107194) (.lf 26441756 26857099))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12637689 12637689) (.lf 13819334 13996473)) (.spT (.lf 12609974 12609974) (.lf 13792369 13969509))) (.lf 18979491 18979491)) (.spT (.spC (.spT (.lf 12582423 12582423) (.lf 13767301 13945829)) (.spT (.lf 12555034 12555034) (.lf 13740477 13919006))) (.lf 18931370 18931370))) (.spC (.spT (.lf 24064035 24064035) (.lf 26402921 26820402)) (.spT (.lf 24021499 24021499) (.lf 26364320 26768935)))) (.spT (.spC (.spT (.spC (.spT (.lf 12527806 12527806) (.lf 13706947 13892675)) (.spT (.lf 12500737 12500737) (.lf 13686888 13865930))) (.lf 18883876 18883876)) (.spT (.spC (.spT (.lf 12473826 12473826) (.lf 13660211 13839384)) (.spT (.lf 12447071 12447071) (.lf 13633557 13812730))) (.lf 18836999 18836999))) (.spC (.spT (.lf 23979576 23979576) (.lf 26318958 26736042)) (.spT (.lf 23938255 23938255) (.lf 26280405 26697489)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12420472 12420472) (.lf 13610270 13788147)) (.spT (.lf 12394027 12394027) (.lf 13583817 13761693))) (.lf 18790727 18790727)) (.spT (.spC (.spT (.lf 12367734 12367734) (.lf 13557208 13735201)) (.spT (.lf 12341592 12341592) (.lf 13530832 13708825))) (.lf 18745050 18745050))) (.spC (.spT (.lf 23897525 23897525) (.lf 26242269 26658707)) (.spT (.lf 23857376 23857376) (.lf 26216667 26620304)))) (.spT (.spC (.spT (.spC (.spT (.lf 12315600 12315600) (.lf 13509328 13681240)) (.spT (.lf 12289756 12289756) (.lf 13476458 13654945))) (.lf 18699958 18699958)) (.spT (.spC (.spT (.lf 12264060 12264060) (.lf 13456688 13634005)) (.spT (.lf 12238510 12238510) (.lf 13430457 13607774))) (.lf 18655440 18655440))) (.spC (.spT (.lf 23817797 23817797) (.lf 26171255 26574560)) (.spT (.lf 23778779 23778779) (.lf 26145672 26536186))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12213104 12213104) (.lf 13409013 13585603)) (.spT (.lf 12187843 12187843) (.lf 13382875 13552930))) (.lf 18611486 18611486)) (.spT (.spC (.spT (.lf 12162723 12162723) (.lf 13363271 13532183)) (.spT (.lf 12137745 12137745) (.lf 13337196 13506108))) (.lf 18568088 18568088))) (.spC (.spT (.lf 23740311 23740311) (.lf 26094705 26500103)) (.spT (.lf 23702385 23702385) (.lf 26069222 26474620)))) (.spT (.spC (.spT (.spC (.spT (.lf 12112907 12112907) (.lf 13309314 13476525)) (.spT (.lf 12088207 12088207) (.lf 13283319 13450530))) (.lf 18525234 18525234)) (.spT (.spC (.spT (.lf 12063645 12063645) (.lf 13258943 13436461)) (.spT (.lf 12039220 12039220) (.lf 13239540 13410590))) (.lf 18482917 18482917))) (.spC (.spT (.lf 23664990 23664990) (.lf 26043739 26438820)) (.spT (.lf 23628119 23628119) (.lf 26005663 26400744)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12014930 12014930) (.lf 13220270 13385029)) (.spT (.lf 11990774 11990774) (.lf 13194475 13365683))) (.lf 18441127 18441127)) (.spT (.spC (.spT (.lf 11966751 11966751) (.lf 13170105 13338765)) (.spT (.lf 11942860 11942860) (.lf 13150851 13319510))) (.lf 18242507 18504680))) (.spC (.spT (.lf 23591761 23591761) (.lf 25973280 26364941)) (.spT (.lf 23555909 23555909) (.lf 25935234 26326894)))) (.spT (.spC (.spT (.spC (.spT (.lf 11919100 11919100) (.lf 13123293 13288676)) (.spT (.lf 11895470 11895470) (.lf 13104097 13269481))) (.spC (.lf 18247761 18512770) (.lf 18247761 18512770))) (.spT (.spC (.spT (.lf 11871969 11871969) (.lf 13078503 13243999)) (.spT (.lf 11848595 11848595) (.lf 13052984 13218480))) (.spC (.lf 18194353 18520238) (.lf 18308845 18308845)))) (.spC (.spT (.lf 23520553 23520553) (.lf 25897317 26301295)) (.spT (.lf 23485686 23485686) (.lf 25872039 26263378))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11825349 11825349) (.lf 13031851 13200274)) (.spT (.lf 11802228 11802228) (.lf 13006398 13174821))) (.spC (.lf 18147157 18475552) (.lf 18269199 18269199))) (.spT (.spC (.spT (.lf 11779231 11779231) (.lf 12989878 13150971)) (.spT (.lf 11756358 11756358) (.lf 12964605 13132017))) (.spC (.lf 18102917 18423415) (.lf 18102917 18352700)))) (.spC (.spT (.lf 23451299 23451299) (.lf 25846631 26232852)) (.spT (.lf 23417385 23417385) (.lf 25821439 26195064)))) (.spT (.spC (.spT (.spC (.spT (.lf 11733608 11733608) (.lf 12954029 13115538)) (.spT (.lf 11710980 11710980) (.lf 12928826 13090336))) (.spC (.lf 18052958 18373432) (.spT (.lf 16895275 16895275) (.lf 18070587 18311727)))) (.spT (.spC (.spT (.lf 11688472 11688472) (.lf 14281956 14281956)) (.spT (.lf 11666084 11666084) (.lf 14260902 14260902))) (.spC (.spT (.lf 16875439 16875439) (.lf 18052893 18293931)) (.spT (.lf 16855720 16855720) (.lf 18026513 18276344))))) (.spC (.spT (.lf 23383935 23383935) (.lf 25773689 26169470)) (.spT (.lf 23350942 23350942) (.lf 28539244 28539244)))))) = true) :=
  ⟨c4_B0b_sub_64, c4_B0b_sub_65, c4_B0b_sub_66, c4_B0b_sub_67⟩

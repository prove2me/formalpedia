-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:09.416694+00:00
-- url     : https://prove2.me/submissions/132f81ee-4ac5-460a-9350-5ec3722c844d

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

private theorem c4_B1a_sub_34_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12674942 13500447) (.lf 17766391 17766391)) (.spT (.lf 12586012 13455556) (.lf 17719630 17719630))) (.spC (.spT (.lf 22456645 22456645) (.lf 23909922 25672714)) (.spT (.lf 22413583 22413583) (.lf 23874932 25626060)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12541751 13414470) (.lf 12541751 13414470)) (.lf 17673422 17673422)) (.spT (.spC (.lf 12505044 13378270) (.lf 12505044 13378270)) (.lf 17627760 17627760))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22371066 22371066) (.lf 23842814 25576495)) (.spT (.lf 22329083 22329083) (.lf 23807905 25541586))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12467094 13329698) (.lf 12424481 13293173)) (.lf 17582632 17582632)) (.spT (.spC (.lf 12367329 13223357) (.lf 12367329 13223357)) (.lf 17538032 17538032))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22287627 22287627) (.lf 23764321 25493477)) (.spT (.lf 22246689 22246689) (.lf 23729527 25458683))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12335652 13193073) (.spT (.lf 11591480 11591480) (.lf 12335652 13193073))) (.lf 17493949 17493949)) (.spT (.spC (.lf 12293612 13151617) (.spT (.lf 11543480 11543480) (.lf 12287610 13145614))) (.lf 17450376 17450376))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22206260 22206260) (.lf 23697498 25413282)) (.spT (.lf 22166331 22166331) (.lf 23651213 25366998))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11519672 11519672) (.lf 12269463 13122484)) (.spT (.lf 11495990 11495990) (.lf 12245511 13098532))) (.lf 17407304 17407304)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11472434 11472434) (.lf 12221611 13073994)) (.spT (.lf 11449003 11449003) (.lf 12203700 13044142))) (.lf 17364725 17364725)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22126895 22126895) (.lf 23616335 25326914)) (.spT (.lf 22087943 22087943) (.lf 23581758 25292337))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11425695 11425695) (.lf 12179914 13027303)) (.spT (.lf 11402509 11402509) (.lf 12150163 12997552))) (.lf 17322632 17322632)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p11 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11379445 11379445) (.lf 12135255 12980756)) (.spT (.lf 11356502 11356502) (.lf 12111622 12957123))) (.lf 17281016 17281016)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p12 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22049468 22049468) (.lf 23547181 25246938)) (.spT (.lf 22011462 22011462) (.lf 23512755 25212512))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p13 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11333679 11333679) (.lf 12085000 12929735)) (.spT (.lf 11310974 11310974) (.lf 12073221 12906177))) (.lf 17239870 17239870)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p14 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11288387 11288387) (.lf 12049663 12883112)) (.spT (.lf 11265916 11265916) (.lf 12026175 12859623))) (.lf 17199186 17199186)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p15 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21973916 21973916) (.lf 23483705 25179284)) (.spT (.lf 21936825 21936825) (.lf 23449288 25133395))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p16 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11243562 11243562) (.lf 12008552 12840548)) (.spT (.lf 11221323 11221323) (.lf 11985121 12811259))) (.lf 17158957 17158957)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p17 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11199198 11199198) (.lf 11967565 12794192)) (.spT (.lf 11177186 11177186) (.lf 11950043 12776670))) (.lf 17119176 17119176)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_34_p18 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21900180 21900180) (.lf 23414972 25104815)) (.spT (.lf 21863975 21863975) (.lf 23392128 25070549))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_34 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12674942 13500447) (.lf 17766391 17766391)) (.spT (.lf 12586012 13455556) (.lf 17719630 17719630))) (.spC (.spT (.lf 22456645 22456645) (.lf 23909922 25672714)) (.spT (.lf 22413583 22413583) (.lf 23874932 25626060)))) (.spT (.spC (.spT (.spC (.lf 12541751 13414470) (.lf 12541751 13414470)) (.lf 17673422 17673422)) (.spT (.spC (.lf 12505044 13378270) (.lf 12505044 13378270)) (.lf 17627760 17627760))) (.spC (.spT (.lf 22371066 22371066) (.lf 23842814 25576495)) (.spT (.lf 22329083 22329083) (.lf 23807905 25541586))))) (.spC (.spT (.spC (.spT (.spC (.lf 12467094 13329698) (.lf 12424481 13293173)) (.lf 17582632 17582632)) (.spT (.spC (.lf 12367329 13223357) (.lf 12367329 13223357)) (.lf 17538032 17538032))) (.spC (.spT (.lf 22287627 22287627) (.lf 23764321 25493477)) (.spT (.lf 22246689 22246689) (.lf 23729527 25458683)))) (.spT (.spC (.spT (.spC (.lf 12335652 13193073) (.spT (.lf 11591480 11591480) (.lf 12335652 13193073))) (.lf 17493949 17493949)) (.spT (.spC (.lf 12293612 13151617) (.spT (.lf 11543480 11543480) (.lf 12287610 13145614))) (.lf 17450376 17450376))) (.spC (.spT (.lf 22206260 22206260) (.lf 23697498 25413282)) (.spT (.lf 22166331 22166331) (.lf 23651213 25366998)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11519672 11519672) (.lf 12269463 13122484)) (.spT (.lf 11495990 11495990) (.lf 12245511 13098532))) (.lf 17407304 17407304)) (.spT (.spC (.spT (.lf 11472434 11472434) (.lf 12221611 13073994)) (.spT (.lf 11449003 11449003) (.lf 12203700 13044142))) (.lf 17364725 17364725))) (.spC (.spT (.lf 22126895 22126895) (.lf 23616335 25326914)) (.spT (.lf 22087943 22087943) (.lf 23581758 25292337)))) (.spT (.spC (.spT (.spC (.spT (.lf 11425695 11425695) (.lf 12179914 13027303)) (.spT (.lf 11402509 11402509) (.lf 12150163 12997552))) (.lf 17322632 17322632)) (.spT (.spC (.spT (.lf 11379445 11379445) (.lf 12135255 12980756)) (.spT (.lf 11356502 11356502) (.lf 12111622 12957123))) (.lf 17281016 17281016))) (.spC (.spT (.lf 22049468 22049468) (.lf 23547181 25246938)) (.spT (.lf 22011462 22011462) (.lf 23512755 25212512))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11333679 11333679) (.lf 12085000 12929735)) (.spT (.lf 11310974 11310974) (.lf 12073221 12906177))) (.lf 17239870 17239870)) (.spT (.spC (.spT (.lf 11288387 11288387) (.lf 12049663 12883112)) (.spT (.lf 11265916 11265916) (.lf 12026175 12859623))) (.lf 17199186 17199186))) (.spC (.spT (.lf 21973916 21973916) (.lf 23483705 25179284)) (.spT (.lf 21936825 21936825) (.lf 23449288 25133395)))) (.spT (.spC (.spT (.spC (.spT (.lf 11243562 11243562) (.lf 12008552 12840548)) (.spT (.lf 11221323 11221323) (.lf 11985121 12811259))) (.lf 17158957 17158957)) (.spT (.spC (.spT (.lf 11199198 11199198) (.lf 11967565 12794192)) (.spT (.lf 11177186 11177186) (.lf 11950043 12776670))) (.lf 17119176 17119176))) (.spC (.spT (.lf 21900180 21900180) (.lf 23414972 25104815)) (.spT (.lf 21863975 21863975) (.lf 23392128 25070549))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) c4_B1a_sub_34_p0 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_34_p1 c4_B1a_sub_34_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_34_p3 c4_B1a_sub_34_p4) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_34_p5 c4_B1a_sub_34_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩) (by decide +kernel) c4_B1a_sub_34_p7 c4_B1a_sub_34_p8) c4_B1a_sub_34_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩) (by decide +kernel) c4_B1a_sub_34_p10 c4_B1a_sub_34_p11) c4_B1a_sub_34_p12)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩) (by decide +kernel) c4_B1a_sub_34_p13 c4_B1a_sub_34_p14) c4_B1a_sub_34_p15) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩) (by decide +kernel) c4_B1a_sub_34_p16 c4_B1a_sub_34_p17) c4_B1a_sub_34_p18))))

private theorem c4_B1a_sub_35_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11155287 11155287) (.lf 11925304 12745155)) (.spT (.lf 11133499 11133499) (.lf 11902001 12721852))) (.lf 17079836 17079836)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11111822 11111822) (.lf 11884524 12704863)) (.spT (.lf 11090255 11090255) (.lf 11872906 12681628))) (.lf 17040931 17040931)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21828202 21828202) (.lf 23355017 25023815)) (.spT (.lf 21792855 21792855) (.lf 23320872 24989670))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11068796 11068796) (.lf 11848989 12663715)) (.spT (.lf 11047446 11047446) (.lf 11825914 12634871))) (.lf 17002452 17002452)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11026204 11026204) (.lf 11802873 12610953)) (.spT (.lf 11005068 11005068) (.lf 11779865 12587945))) (.lf 16964395 16964395)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21757928 21757928) (.lf 23291630 24961244)) (.spT (.lf 21723413 21723413) (.lf 23268884 24927126))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10984037 10984037) (.lf 11762589 12565791)) (.spT (.lf 10963112 10963112) (.lf 11751114 12554316))) (.lf 16926752 16926752)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10942290 10942290) (.lf 11739605 12536773)) (.spT (.lf 10921572 10921572) (.lf 11705278 12502446))) (.lf 16889517 16889517)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21689305 21689305) (.lf 23234782 24894075)) (.spT (.lf 21655596 21655596) (.lf 23212114 24860073))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10900957 10900957) (.lf 11688176 12489251)) (.spT (.lf 10880443 10880443) (.lf 11665348 12466422))) (.lf 16852684 16852684)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10860031 10860031) (.lf 11648210 12444067)) (.spT (.lf 10839719 10839719) (.lf 11631139 12426996))) (.lf 16816248 16816248)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_35_p11 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21622282 21622282) (.lf 23166816 24815829)) (.spT (.lf 21589356 21589356) (.lf 23144225 24793238))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_35 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11155287 11155287) (.lf 11925304 12745155)) (.spT (.lf 11133499 11133499) (.lf 11902001 12721852))) (.lf 17079836 17079836)) (.spT (.spC (.spT (.lf 11111822 11111822) (.lf 11884524 12704863)) (.spT (.lf 11090255 11090255) (.lf 11872906 12681628))) (.lf 17040931 17040931))) (.spC (.spT (.lf 21828202 21828202) (.lf 23355017 25023815)) (.spT (.lf 21792855 21792855) (.lf 23320872 24989670)))) (.spT (.spC (.spT (.spC (.spT (.lf 11068796 11068796) (.lf 11848989 12663715)) (.spT (.lf 11047446 11047446) (.lf 11825914 12634871))) (.lf 17002452 17002452)) (.spT (.spC (.spT (.lf 11026204 11026204) (.lf 11802873 12610953)) (.spT (.lf 11005068 11005068) (.lf 11779865 12587945))) (.lf 16964395 16964395))) (.spC (.spT (.lf 21757928 21757928) (.lf 23291630 24961244)) (.spT (.lf 21723413 21723413) (.lf 23268884 24927126))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10984037 10984037) (.lf 11762589 12565791)) (.spT (.lf 10963112 10963112) (.lf 11751114 12554316))) (.lf 16926752 16926752)) (.spT (.spC (.spT (.lf 10942290 10942290) (.lf 11739605 12536773)) (.spT (.lf 10921572 10921572) (.lf 11705278 12502446))) (.lf 16889517 16889517))) (.spC (.spT (.lf 21689305 21689305) (.lf 23234782 24894075)) (.spT (.lf 21655596 21655596) (.lf 23212114 24860073)))) (.spT (.spC (.spT (.spC (.spT (.lf 10900957 10900957) (.lf 11688176 12489251)) (.spT (.lf 10880443 10880443) (.lf 11665348 12466422))) (.lf 16852684 16852684)) (.spT (.spC (.spT (.lf 10860031 10860031) (.lf 11648210 12444067)) (.spT (.lf 10839719 10839719) (.lf 11631139 12426996))) (.lf 16816248 16816248))) (.spC (.spT (.lf 21622282 21622282) (.lf 23166816 24815829)) (.spT (.lf 21589356 21589356) (.lf 23144225 24793238)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩) (by decide +kernel) c4_B1a_sub_35_p0 c4_B1a_sub_35_p1) c4_B1a_sub_35_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩) (by decide +kernel) c4_B1a_sub_35_p3 c4_B1a_sub_35_p4) c4_B1a_sub_35_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩) (by decide +kernel) c4_B1a_sub_35_p6 c4_B1a_sub_35_p7) c4_B1a_sub_35_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩) (by decide +kernel) c4_B1a_sub_35_p9 c4_B1a_sub_35_p10) c4_B1a_sub_35_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12674942 13500447) (.lf 17766391 17766391)) (.spT (.lf 12586012 13455556) (.lf 17719630 17719630))) (.spC (.spT (.lf 22456645 22456645) (.lf 23909922 25672714)) (.spT (.lf 22413583 22413583) (.lf 23874932 25626060)))) (.spT (.spC (.spT (.spC (.lf 12541751 13414470) (.lf 12541751 13414470)) (.lf 17673422 17673422)) (.spT (.spC (.lf 12505044 13378270) (.lf 12505044 13378270)) (.lf 17627760 17627760))) (.spC (.spT (.lf 22371066 22371066) (.lf 23842814 25576495)) (.spT (.lf 22329083 22329083) (.lf 23807905 25541586))))) (.spC (.spT (.spC (.spT (.spC (.lf 12467094 13329698) (.lf 12424481 13293173)) (.lf 17582632 17582632)) (.spT (.spC (.lf 12367329 13223357) (.lf 12367329 13223357)) (.lf 17538032 17538032))) (.spC (.spT (.lf 22287627 22287627) (.lf 23764321 25493477)) (.spT (.lf 22246689 22246689) (.lf 23729527 25458683)))) (.spT (.spC (.spT (.spC (.lf 12335652 13193073) (.spT (.lf 11591480 11591480) (.lf 12335652 13193073))) (.lf 17493949 17493949)) (.spT (.spC (.lf 12293612 13151617) (.spT (.lf 11543480 11543480) (.lf 12287610 13145614))) (.lf 17450376 17450376))) (.spC (.spT (.lf 22206260 22206260) (.lf 23697498 25413282)) (.spT (.lf 22166331 22166331) (.lf 23651213 25366998)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11519672 11519672) (.lf 12269463 13122484)) (.spT (.lf 11495990 11495990) (.lf 12245511 13098532))) (.lf 17407304 17407304)) (.spT (.spC (.spT (.lf 11472434 11472434) (.lf 12221611 13073994)) (.spT (.lf 11449003 11449003) (.lf 12203700 13044142))) (.lf 17364725 17364725))) (.spC (.spT (.lf 22126895 22126895) (.lf 23616335 25326914)) (.spT (.lf 22087943 22087943) (.lf 23581758 25292337)))) (.spT (.spC (.spT (.spC (.spT (.lf 11425695 11425695) (.lf 12179914 13027303)) (.spT (.lf 11402509 11402509) (.lf 12150163 12997552))) (.lf 17322632 17322632)) (.spT (.spC (.spT (.lf 11379445 11379445) (.lf 12135255 12980756)) (.spT (.lf 11356502 11356502) (.lf 12111622 12957123))) (.lf 17281016 17281016))) (.spC (.spT (.lf 22049468 22049468) (.lf 23547181 25246938)) (.spT (.lf 22011462 22011462) (.lf 23512755 25212512))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11333679 11333679) (.lf 12085000 12929735)) (.spT (.lf 11310974 11310974) (.lf 12073221 12906177))) (.lf 17239870 17239870)) (.spT (.spC (.spT (.lf 11288387 11288387) (.lf 12049663 12883112)) (.spT (.lf 11265916 11265916) (.lf 12026175 12859623))) (.lf 17199186 17199186))) (.spC (.spT (.lf 21973916 21973916) (.lf 23483705 25179284)) (.spT (.lf 21936825 21936825) (.lf 23449288 25133395)))) (.spT (.spC (.spT (.spC (.spT (.lf 11243562 11243562) (.lf 12008552 12840548)) (.spT (.lf 11221323 11221323) (.lf 11985121 12811259))) (.lf 17158957 17158957)) (.spT (.spC (.spT (.lf 11199198 11199198) (.lf 11967565 12794192)) (.spT (.lf 11177186 11177186) (.lf 11950043 12776670))) (.lf 17119176 17119176))) (.spC (.spT (.lf 21900180 21900180) (.lf 23414972 25104815)) (.spT (.lf 21863975 21863975) (.lf 23392128 25070549))))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11155287 11155287) (.lf 11925304 12745155)) (.spT (.lf 11133499 11133499) (.lf 11902001 12721852))) (.lf 17079836 17079836)) (.spT (.spC (.spT (.lf 11111822 11111822) (.lf 11884524 12704863)) (.spT (.lf 11090255 11090255) (.lf 11872906 12681628))) (.lf 17040931 17040931))) (.spC (.spT (.lf 21828202 21828202) (.lf 23355017 25023815)) (.spT (.lf 21792855 21792855) (.lf 23320872 24989670)))) (.spT (.spC (.spT (.spC (.spT (.lf 11068796 11068796) (.lf 11848989 12663715)) (.spT (.lf 11047446 11047446) (.lf 11825914 12634871))) (.lf 17002452 17002452)) (.spT (.spC (.spT (.lf 11026204 11026204) (.lf 11802873 12610953)) (.spT (.lf 11005068 11005068) (.lf 11779865 12587945))) (.lf 16964395 16964395))) (.spC (.spT (.lf 21757928 21757928) (.lf 23291630 24961244)) (.spT (.lf 21723413 21723413) (.lf 23268884 24927126))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10984037 10984037) (.lf 11762589 12565791)) (.spT (.lf 10963112 10963112) (.lf 11751114 12554316))) (.lf 16926752 16926752)) (.spT (.spC (.spT (.lf 10942290 10942290) (.lf 11739605 12536773)) (.spT (.lf 10921572 10921572) (.lf 11705278 12502446))) (.lf 16889517 16889517))) (.spC (.spT (.lf 21689305 21689305) (.lf 23234782 24894075)) (.spT (.lf 21655596 21655596) (.lf 23212114 24860073)))) (.spT (.spC (.spT (.spC (.spT (.lf 10900957 10900957) (.lf 11688176 12489251)) (.spT (.lf 10880443 10880443) (.lf 11665348 12466422))) (.lf 16852684 16852684)) (.spT (.spC (.spT (.lf 10860031 10860031) (.lf 11648210 12444067)) (.spT (.lf 10839719 10839719) (.lf 11631139 12426996))) (.lf 16816248 16816248))) (.spC (.spT (.lf 21622282 21622282) (.lf 23166816 24815829)) (.spT (.lf 21589356 21589356) (.lf 23144225 24793238)))))) = true) :=
  ⟨c4_B1a_sub_34, c4_B1a_sub_35⟩

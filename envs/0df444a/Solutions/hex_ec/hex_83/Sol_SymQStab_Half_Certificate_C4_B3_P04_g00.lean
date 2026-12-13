-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:12:34.331934+00:00
-- url     : https://prove2.me/submissions/a1fced27-7559-42fe-b768-122d902e0ebf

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_80_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39320785 39320785) (.lf 40977992 46862747)) (.spT (.lf 39278134 39278134) (.lf 40957993 46802750))) (.spC (.spT (.lf 39236477 39236477) (.lf 40937994 46762772)) (.spT (.lf 39195798 39195798) (.lf 40898035 46702833)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_80_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39156080 39156080) (.lf 40878075 46642895)) (.spT (.lf 39117308 39117308) (.lf 40858125 46602994))) (.spC (.spT (.lf 39079465 39079465) (.lf 40838155 46543124)) (.spT (.lf 39042538 39042538) (.lf 40818225 46503262)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_80_p2 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39006510 39006510) (.lf 40798313 46463400)) (.spT (.lf 38971368 38971368) (.lf 40778402 46403666))) (.spC (.spT (.lf 38937097 38937097) (.lf 40758491 46363834)) (.spT (.lf 38903684 38903684) (.lf 40738589 46324031)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_80_p3 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38871116 38871116) (.lf 40718707 46264345)) (.spT (.lf 38839378 38839378) (.lf 40698834 46224600))) (.spC (.spT (.lf 38808459 38808459) (.lf 40678962 46184846)) (.spT (.lf 38778345 38778345) (.lf 40678962 46145120)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_80_p4 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38749025 38749025) (.lf 40659408 46105984)) (.spT (.lf 38720486 38720486) (.lf 40639555 46066277))) (.spC (.spT (.lf 38692717 38692717) (.lf 40639555 46026590)) (.spT (.lf 38665707 38665707) (.lf 40619721 45986922)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_80_p5 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38639443 38639443) (.lf 40619721 45967079)) (.spT (.lf 38613916 38613916) (.lf 40599897 45927431))) (.spC (.spT (.lf 38589114 38589114) (.lf 40599887 45887773)) (.spT (.lf 38565027 38565027) (.lf 40580073 45848144)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_80_p6 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38541645 38541645) (.lf 40580073 45828329)) (.spT (.lf 38518958 38518958) (.lf 40560258 45788700))) (.spC (.spT (.lf 38496956 38496956) (.lf 40560268 45768905)) (.spT (.lf 38475629 38475629) (.lf 40560268 45729295)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_80_p7 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38454968 38454968) (.lf 40540473 45709519)) (.spT (.lf 38434964 38434964) (.lf 40540473 45669929))) (.spC (.spT (.lf 38415608 38415608) (.lf 40540473 45650134)) (.spT (.lf 38396891 38396891) (.lf 40540473 45630339)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_80 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39320785 39320785) (.lf 40977992 46862747)) (.spT (.lf 39278134 39278134) (.lf 40957993 46802750))) (.spC (.spT (.lf 39236477 39236477) (.lf 40937994 46762772)) (.spT (.lf 39195798 39195798) (.lf 40898035 46702833)))) (.spC (.spC (.spT (.lf 39156080 39156080) (.lf 40878075 46642895)) (.spT (.lf 39117308 39117308) (.lf 40858125 46602994))) (.spC (.spT (.lf 39079465 39079465) (.lf 40838155 46543124)) (.spT (.lf 39042538 39042538) (.lf 40818225 46503262))))) (.spC (.spC (.spC (.spT (.lf 39006510 39006510) (.lf 40798313 46463400)) (.spT (.lf 38971368 38971368) (.lf 40778402 46403666))) (.spC (.spT (.lf 38937097 38937097) (.lf 40758491 46363834)) (.spT (.lf 38903684 38903684) (.lf 40738589 46324031)))) (.spC (.spC (.spT (.lf 38871116 38871116) (.lf 40718707 46264345)) (.spT (.lf 38839378 38839378) (.lf 40698834 46224600))) (.spC (.spT (.lf 38808459 38808459) (.lf 40678962 46184846)) (.spT (.lf 38778345 38778345) (.lf 40678962 46145120)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38749025 38749025) (.lf 40659408 46105984)) (.spT (.lf 38720486 38720486) (.lf 40639555 46066277))) (.spC (.spT (.lf 38692717 38692717) (.lf 40639555 46026590)) (.spT (.lf 38665707 38665707) (.lf 40619721 45986922)))) (.spC (.spC (.spT (.lf 38639443 38639443) (.lf 40619721 45967079)) (.spT (.lf 38613916 38613916) (.lf 40599897 45927431))) (.spC (.spT (.lf 38589114 38589114) (.lf 40599887 45887773)) (.spT (.lf 38565027 38565027) (.lf 40580073 45848144))))) (.spC (.spC (.spC (.spT (.lf 38541645 38541645) (.lf 40580073 45828329)) (.spT (.lf 38518958 38518958) (.lf 40560258 45788700))) (.spC (.spT (.lf 38496956 38496956) (.lf 40560268 45768905)) (.spT (.lf 38475629 38475629) (.lf 40560268 45729295)))) (.spC (.spC (.spT (.lf 38454968 38454968) (.lf 40540473 45709519)) (.spT (.lf 38434964 38434964) (.lf 40540473 45669929))) (.spC (.spT (.lf 38415608 38415608) (.lf 40540473 45650134)) (.spT (.lf 38396891 38396891) (.lf 40540473 45630339))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B3_sub_80_p0 c4_B3_sub_80_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B3_sub_80_p2 c4_B3_sub_80_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B3_sub_80_p4 c4_B3_sub_80_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B3_sub_80_p6 c4_B3_sub_80_p7)))

private theorem c4_B3_sub_81_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67711427 67711427) (.lf 71051666 83107264)) (.spT (.lf 67531671 67531671) (.lf 70947637 82829854))) (.spC (.spT (.lf 67361584 67361584) (.lf 70809338 82622371)) (.spT (.lf 67200758 67200758) (.lf 70740188 82380347)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_81_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67048813 67048813) (.lf 70636497 82172897)) (.spT (.lf 66905388 66905388) (.lf 70533076 81966055))) (.spC (.spT (.lf 66770142 66770142) (.lf 70464128 81793788)) (.spT (.lf 66642756 66642756) (.lf 70395383 81587551)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_81_p2 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66522925 66522925) (.lf 70328126 81418125)) (.spT (.lf 66410363 66410363) (.lf 70259479 81246510))) (.spC (.spT (.lf 66304799 66304799) (.lf 70225156 81109234)) (.spT (.lf 66205976 66205976) (.lf 70156610 80937869)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_81_p3 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66113650 66113650) (.lf 70122354 80800761)) (.spT (.lf 66027591 66027591) (.lf 70088115 80663803))) (.spC (.spT (.lf 65947580 65947580) (.lf 70088115 80561135)) (.spT (.lf 65873409 65873409) (.lf 70053909 80424311)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_81_p4 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65804881 65804881) (.lf 70020419 80324293)) (.spT (.lf 65741807 65741807) (.lf 70020419 80221774))) (.spC (.spT (.lf 65684009 65684009) (.lf 70020419 80119272)) (.spT (.lf 65631318 65631318) (.lf 70020419 80050893)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_81_p5 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65583572 65583572) (.lf 70020353 79948457)) (.spT (.lf 65540617 65540617) (.lf 70020353 79880111))) (.spC (.spT (.lf 65502306 65502306) (.lf 70020386 79811665)) (.spT (.lf 65468498 65468498) (.lf 70054592 79743253)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_81_p6 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65439062 65439062) (.lf 70054442 79674940)) (.spT (.lf 65413868 65413868) (.lf 70088665 79606494))) (.spC (.spT (.lf 65392797 65392797) (.lf 70122855 79572304)) (.spT (.lf 65375730 65375730) (.lf 70157111 79538048)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_81_p7 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65362558 65362558) (.lf 70191418 79503708)) (.spT (.lf 65353175 65353175) (.lf 70225691 79435161))) (.spC (.spT (.lf 65347478 65347478) (.lf 70260014 79400821)) (.spT (.lf 65345371 65345371) (.lf 70328661 79400821)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_81 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 67711427 67711427) (.lf 71051666 83107264)) (.spT (.lf 67531671 67531671) (.lf 70947637 82829854))) (.spC (.spT (.lf 67361584 67361584) (.lf 70809338 82622371)) (.spT (.lf 67200758 67200758) (.lf 70740188 82380347)))) (.spC (.spC (.spT (.lf 67048813 67048813) (.lf 70636497 82172897)) (.spT (.lf 66905388 66905388) (.lf 70533076 81966055))) (.spC (.spT (.lf 66770142 66770142) (.lf 70464128 81793788)) (.spT (.lf 66642756 66642756) (.lf 70395383 81587551))))) (.spC (.spC (.spC (.spT (.lf 66522925 66522925) (.lf 70328126 81418125)) (.spT (.lf 66410363 66410363) (.lf 70259479 81246510))) (.spC (.spT (.lf 66304799 66304799) (.lf 70225156 81109234)) (.spT (.lf 66205976 66205976) (.lf 70156610 80937869)))) (.spC (.spC (.spT (.lf 66113650 66113650) (.lf 70122354 80800761)) (.spT (.lf 66027591 66027591) (.lf 70088115 80663803))) (.spC (.spT (.lf 65947580 65947580) (.lf 70088115 80561135)) (.spT (.lf 65873409 65873409) (.lf 70053909 80424311)))))) (.spC (.spC (.spC (.spC (.spT (.lf 65804881 65804881) (.lf 70020419 80324293)) (.spT (.lf 65741807 65741807) (.lf 70020419 80221774))) (.spC (.spT (.lf 65684009 65684009) (.lf 70020419 80119272)) (.spT (.lf 65631318 65631318) (.lf 70020419 80050893)))) (.spC (.spC (.spT (.lf 65583572 65583572) (.lf 70020353 79948457)) (.spT (.lf 65540617 65540617) (.lf 70020353 79880111))) (.spC (.spT (.lf 65502306 65502306) (.lf 70020386 79811665)) (.spT (.lf 65468498 65468498) (.lf 70054592 79743253))))) (.spC (.spC (.spC (.spT (.lf 65439062 65439062) (.lf 70054442 79674940)) (.spT (.lf 65413868 65413868) (.lf 70088665 79606494))) (.spC (.spT (.lf 65392797 65392797) (.lf 70122855 79572304)) (.spT (.lf 65375730 65375730) (.lf 70157111 79538048)))) (.spC (.spC (.spT (.lf 65362558 65362558) (.lf 70191418 79503708)) (.spT (.lf 65353175 65353175) (.lf 70225691 79435161))) (.spC (.spT (.lf 65347478 65347478) (.lf 70260014 79400821)) (.spT (.lf 65345371 65345371) (.lf 70328661 79400821))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B3_sub_81_p0 c4_B3_sub_81_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B3_sub_81_p2 c4_B3_sub_81_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B3_sub_81_p4 c4_B3_sub_81_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B3_sub_81_p6 c4_B3_sub_81_p7)))

private theorem c4_B3_sub_82_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108973634 127670643) (.lf 127969038 150665080)) (.spT (.lf 108867214 127068250) (.lf 127844068 150040231))) (.spC (.spT (.lf 108708104 126540952) (.lf 127657222 149479359)) (.spT (.lf 108655023 126115824) (.lf 127594890 149043031)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_82_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108602150 125692810) (.lf 127532800 148608860)) (.spT (.lf 108602150 126315346) (.lf 127532800 148235046))) (.spC (.spT (.lf 108655204 125495316) (.lf 127595103 147924142)) (.spT (.lf 108761313 125224203) (.lf 127719707 147674933)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_82_p2 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108865429 125015465) (.lf 127841972 147487687)) (.spT (.lf 108971795 124806149) (.lf 127966879 147300327))) (.spC (.spT (.lf 109131604 124647888) (.lf 128154544 147175054)) (.spT (.lf 109291543 124552267) (.lf 128342362 147112448)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_82_p3 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109504692 124445294) (.lf 128592666 147049474)) (.spT (.lf 109215480 124401102) (.lf 128844069 147049474))) (.spC (.spT (.lf 109429001 124356824) (.lf 129095964 147049474)) (.spT (.lf 109696422 124301368) (.lf 129411448 147049474)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_82 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 108973634 127670643) (.lf 127969038 150665080)) (.spT (.lf 108867214 127068250) (.lf 127844068 150040231))) (.spC (.spT (.lf 108708104 126540952) (.lf 127657222 149479359)) (.spT (.lf 108655023 126115824) (.lf 127594890 149043031)))) (.spC (.spC (.spT (.lf 108602150 125692810) (.lf 127532800 148608860)) (.spT (.lf 108602150 126315346) (.lf 127532800 148235046))) (.spC (.spT (.lf 108655204 125495316) (.lf 127595103 147924142)) (.spT (.lf 108761313 125224203) (.lf 127719707 147674933))))) (.spC (.spC (.spC (.spT (.lf 108865429 125015465) (.lf 127841972 147487687)) (.spT (.lf 108971795 124806149) (.lf 127966879 147300327))) (.spC (.spT (.lf 109131604 124647888) (.lf 128154544 147175054)) (.spT (.lf 109291543 124552267) (.lf 128342362 147112448)))) (.spC (.spC (.spT (.lf 109504692 124445294) (.lf 128592666 147049474)) (.spT (.lf 109215480 124401102) (.lf 128844069 147049474))) (.spC (.spT (.lf 109429001 124356824) (.lf 129095964 147049474)) (.spT (.lf 109696422 124301368) (.lf 129411448 147049474)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B3_sub_82_p0 c4_B3_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B3_sub_82_p2 c4_B3_sub_82_p3))

private theorem c4_B3_sub_83_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 202685048 241102715) (.lf 202685048 241102715)) (.lf 240219316 286613015)) (.spT (.spC (.lf 202784015 239438369) (.lf 202784015 239438369)) (.lf 240336611 284970891))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_83_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 203080917 238317427) (.lf 203080917 238317427)) (.lf 240688495 283916614)) (.spT (.spC (.lf 203477560 237759189) (.lf 203477560 237759189)) (.lf 241158589 282976425))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_83_p2 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 204167635 237482187) (.lf 204167635 237482187)) (.lf 241976456 282616468)) (.spT (.spC (.lf 205166987 237380286) (.lf 205166987 237380286)) (.lf 310549957 310549957))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_83_p3 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 206068561 237657639) (.lf 206068561 237657639)) (.lf 311505975 311505975)) (.spT (.spC (.lf 207482757 237828801) (.lf 207482757 237828801)) (.lf 312688704 312688704))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_83 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 202685048 241102715) (.lf 202685048 241102715)) (.lf 240219316 286613015)) (.spT (.spC (.lf 202784015 239438369) (.lf 202784015 239438369)) (.lf 240336611 284970891))) (.spC (.spT (.spC (.lf 203080917 238317427) (.lf 203080917 238317427)) (.lf 240688495 283916614)) (.spT (.spC (.lf 203477560 237759189) (.lf 203477560 237759189)) (.lf 241158589 282976425)))) (.spC (.spC (.spT (.spC (.lf 204167635 237482187) (.lf 204167635 237482187)) (.lf 241976456 282616468)) (.spT (.spC (.lf 205166987 237380286) (.lf 205166987 237380286)) (.lf 310549957 310549957))) (.spC (.spT (.spC (.lf 206068561 237657639) (.lf 206068561 237657639)) (.lf 311505975 311505975)) (.spT (.spC (.lf 207482757 237828801) (.lf 207482757 237828801)) (.lf 312688704 312688704))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B3_sub_83_p0 c4_B3_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B3_sub_83_p2 c4_B3_sub_83_p3))

private theorem c4_B3_sub_84_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 387008018 469719756) (.lf 387008018 469719756)) (.lf 529448469 653369394)) (.spT (.spC (.lf 388899553 465237869) (.lf 388899553 465237869)) (.lf 532936425 648884880))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_84_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 392318465 464423893) (.lf 392318465 464423893)) (.lf 537621600 647869101)) (.spT (.spC (.spT (.lf 358236848 419591180) (.lf 395295832 464370787)) (.lf 395488942 464177677)) (.lf 543567360 647206280))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_84 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 387008018 469719756) (.lf 387008018 469719756)) (.lf 529448469 653369394)) (.spT (.spC (.lf 388899553 465237869) (.lf 388899553 465237869)) (.lf 532936425 648884880))) (.spC (.spT (.spC (.lf 392318465 464423893) (.lf 392318465 464423893)) (.lf 537621600 647869101)) (.spT (.spC (.spT (.lf 358236848 419591180) (.lf 395295832 464370787)) (.lf 395488942 464177677)) (.lf 543567360 647206280)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B3_sub_84_p0 c4_B3_sub_84_p1)

private theorem c4_B3_sub_85_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 667129892 840487373) (.lf 736143329 933943069)) (.spT (.lf 672492727 833461666) (.lf 740465110 926019805))) (.lf 999307250 1302071163)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_85_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 679061554 830554687) (.lf 747697884 922556575)) (.spT (.lf 687741791 830857670) (.lf 757255477 922556575))) (.lf 1019982573 1286100866)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_85 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 667129892 840487373) (.lf 736143329 933943069)) (.spT (.lf 672492727 833461666) (.lf 740465110 926019805))) (.lf 999307250 1302071163)) (.spT (.spC (.spT (.lf 679061554 830554687) (.lf 747697884 922556575)) (.spT (.lf 687741791 830857670) (.lf 757255477 922556575))) (.lf 1019982573 1286100866))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B3_sub_85_p0 c4_B3_sub_85_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39320785 39320785) (.lf 40977992 46862747)) (.spT (.lf 39278134 39278134) (.lf 40957993 46802750))) (.spC (.spT (.lf 39236477 39236477) (.lf 40937994 46762772)) (.spT (.lf 39195798 39195798) (.lf 40898035 46702833)))) (.spC (.spC (.spT (.lf 39156080 39156080) (.lf 40878075 46642895)) (.spT (.lf 39117308 39117308) (.lf 40858125 46602994))) (.spC (.spT (.lf 39079465 39079465) (.lf 40838155 46543124)) (.spT (.lf 39042538 39042538) (.lf 40818225 46503262))))) (.spC (.spC (.spC (.spT (.lf 39006510 39006510) (.lf 40798313 46463400)) (.spT (.lf 38971368 38971368) (.lf 40778402 46403666))) (.spC (.spT (.lf 38937097 38937097) (.lf 40758491 46363834)) (.spT (.lf 38903684 38903684) (.lf 40738589 46324031)))) (.spC (.spC (.spT (.lf 38871116 38871116) (.lf 40718707 46264345)) (.spT (.lf 38839378 38839378) (.lf 40698834 46224600))) (.spC (.spT (.lf 38808459 38808459) (.lf 40678962 46184846)) (.spT (.lf 38778345 38778345) (.lf 40678962 46145120)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38749025 38749025) (.lf 40659408 46105984)) (.spT (.lf 38720486 38720486) (.lf 40639555 46066277))) (.spC (.spT (.lf 38692717 38692717) (.lf 40639555 46026590)) (.spT (.lf 38665707 38665707) (.lf 40619721 45986922)))) (.spC (.spC (.spT (.lf 38639443 38639443) (.lf 40619721 45967079)) (.spT (.lf 38613916 38613916) (.lf 40599897 45927431))) (.spC (.spT (.lf 38589114 38589114) (.lf 40599887 45887773)) (.spT (.lf 38565027 38565027) (.lf 40580073 45848144))))) (.spC (.spC (.spC (.spT (.lf 38541645 38541645) (.lf 40580073 45828329)) (.spT (.lf 38518958 38518958) (.lf 40560258 45788700))) (.spC (.spT (.lf 38496956 38496956) (.lf 40560268 45768905)) (.spT (.lf 38475629 38475629) (.lf 40560268 45729295)))) (.spC (.spC (.spT (.lf 38454968 38454968) (.lf 40540473 45709519)) (.spT (.lf 38434964 38434964) (.lf 40540473 45669929))) (.spC (.spT (.lf 38415608 38415608) (.lf 40540473 45650134)) (.spT (.lf 38396891 38396891) (.lf 40540473 45630339))))))) = true) ∧
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 67711427 67711427) (.lf 71051666 83107264)) (.spT (.lf 67531671 67531671) (.lf 70947637 82829854))) (.spC (.spT (.lf 67361584 67361584) (.lf 70809338 82622371)) (.spT (.lf 67200758 67200758) (.lf 70740188 82380347)))) (.spC (.spC (.spT (.lf 67048813 67048813) (.lf 70636497 82172897)) (.spT (.lf 66905388 66905388) (.lf 70533076 81966055))) (.spC (.spT (.lf 66770142 66770142) (.lf 70464128 81793788)) (.spT (.lf 66642756 66642756) (.lf 70395383 81587551))))) (.spC (.spC (.spC (.spT (.lf 66522925 66522925) (.lf 70328126 81418125)) (.spT (.lf 66410363 66410363) (.lf 70259479 81246510))) (.spC (.spT (.lf 66304799 66304799) (.lf 70225156 81109234)) (.spT (.lf 66205976 66205976) (.lf 70156610 80937869)))) (.spC (.spC (.spT (.lf 66113650 66113650) (.lf 70122354 80800761)) (.spT (.lf 66027591 66027591) (.lf 70088115 80663803))) (.spC (.spT (.lf 65947580 65947580) (.lf 70088115 80561135)) (.spT (.lf 65873409 65873409) (.lf 70053909 80424311)))))) (.spC (.spC (.spC (.spC (.spT (.lf 65804881 65804881) (.lf 70020419 80324293)) (.spT (.lf 65741807 65741807) (.lf 70020419 80221774))) (.spC (.spT (.lf 65684009 65684009) (.lf 70020419 80119272)) (.spT (.lf 65631318 65631318) (.lf 70020419 80050893)))) (.spC (.spC (.spT (.lf 65583572 65583572) (.lf 70020353 79948457)) (.spT (.lf 65540617 65540617) (.lf 70020353 79880111))) (.spC (.spT (.lf 65502306 65502306) (.lf 70020386 79811665)) (.spT (.lf 65468498 65468498) (.lf 70054592 79743253))))) (.spC (.spC (.spC (.spT (.lf 65439062 65439062) (.lf 70054442 79674940)) (.spT (.lf 65413868 65413868) (.lf 70088665 79606494))) (.spC (.spT (.lf 65392797 65392797) (.lf 70122855 79572304)) (.spT (.lf 65375730 65375730) (.lf 70157111 79538048)))) (.spC (.spC (.spT (.lf 65362558 65362558) (.lf 70191418 79503708)) (.spT (.lf 65353175 65353175) (.lf 70225691 79435161))) (.spC (.spT (.lf 65347478 65347478) (.lf 70260014 79400821)) (.spT (.lf 65345371 65345371) (.lf 70328661 79400821))))))) = true) ∧
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 108973634 127670643) (.lf 127969038 150665080)) (.spT (.lf 108867214 127068250) (.lf 127844068 150040231))) (.spC (.spT (.lf 108708104 126540952) (.lf 127657222 149479359)) (.spT (.lf 108655023 126115824) (.lf 127594890 149043031)))) (.spC (.spC (.spT (.lf 108602150 125692810) (.lf 127532800 148608860)) (.spT (.lf 108602150 126315346) (.lf 127532800 148235046))) (.spC (.spT (.lf 108655204 125495316) (.lf 127595103 147924142)) (.spT (.lf 108761313 125224203) (.lf 127719707 147674933))))) (.spC (.spC (.spC (.spT (.lf 108865429 125015465) (.lf 127841972 147487687)) (.spT (.lf 108971795 124806149) (.lf 127966879 147300327))) (.spC (.spT (.lf 109131604 124647888) (.lf 128154544 147175054)) (.spT (.lf 109291543 124552267) (.lf 128342362 147112448)))) (.spC (.spC (.spT (.lf 109504692 124445294) (.lf 128592666 147049474)) (.spT (.lf 109215480 124401102) (.lf 128844069 147049474))) (.spC (.spT (.lf 109429001 124356824) (.lf 129095964 147049474)) (.spT (.lf 109696422 124301368) (.lf 129411448 147049474)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 202685048 241102715) (.lf 202685048 241102715)) (.lf 240219316 286613015)) (.spT (.spC (.lf 202784015 239438369) (.lf 202784015 239438369)) (.lf 240336611 284970891))) (.spC (.spT (.spC (.lf 203080917 238317427) (.lf 203080917 238317427)) (.lf 240688495 283916614)) (.spT (.spC (.lf 203477560 237759189) (.lf 203477560 237759189)) (.lf 241158589 282976425)))) (.spC (.spC (.spT (.spC (.lf 204167635 237482187) (.lf 204167635 237482187)) (.lf 241976456 282616468)) (.spT (.spC (.lf 205166987 237380286) (.lf 205166987 237380286)) (.lf 310549957 310549957))) (.spC (.spT (.spC (.lf 206068561 237657639) (.lf 206068561 237657639)) (.lf 311505975 311505975)) (.spT (.spC (.lf 207482757 237828801) (.lf 207482757 237828801)) (.lf 312688704 312688704))))) = true) ∧
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 387008018 469719756) (.lf 387008018 469719756)) (.lf 529448469 653369394)) (.spT (.spC (.lf 388899553 465237869) (.lf 388899553 465237869)) (.lf 532936425 648884880))) (.spC (.spT (.spC (.lf 392318465 464423893) (.lf 392318465 464423893)) (.lf 537621600 647869101)) (.spT (.spC (.spT (.lf 358236848 419591180) (.lf 395295832 464370787)) (.lf 395488942 464177677)) (.lf 543567360 647206280)))) = true) ∧
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 667129892 840487373) (.lf 736143329 933943069)) (.spT (.lf 672492727 833461666) (.lf 740465110 926019805))) (.lf 999307250 1302071163)) (.spT (.spC (.spT (.lf 679061554 830554687) (.lf 747697884 922556575)) (.spT (.lf 687741791 830857670) (.lf 757255477 922556575))) (.lf 1019982573 1286100866))) = true) :=
  ⟨c4_B3_sub_80, c4_B3_sub_81, c4_B3_sub_82, c4_B3_sub_83, c4_B3_sub_84, c4_B3_sub_85⟩

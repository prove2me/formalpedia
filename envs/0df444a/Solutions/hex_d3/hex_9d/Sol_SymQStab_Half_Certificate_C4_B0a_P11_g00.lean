-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P11_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:35:56.757574+00:00
-- url     : https://prove2.me/submissions/dd9be8db-392e-481a-a8e7-ca60637febc5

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

private theorem c4_B0a_sub_162_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15172601 15172601) (.lf 16368521 16483292)) (.spT (.lf 15161621 15161621) (.lf 16360533 16467315))) (.lf 21434051 21434051)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15150673 15150673) (.lf 16344602 16459383)) (.spT (.lf 15139754 15139754) (.lf 16336622 16451402))) (.lf 21332651 21494669)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26447606 26447606) (.lf 31461160 31461160)) (.spT (.lf 26429690 26429690) (.lf 31445014 31445014))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spC (.spT (.lf 15128865 15128865) (.lf 16328653 16435580)) (.spT (.lf 15118006 15118006) (.lf 16312714 16427611))) (.spT (.lf 15101773 15101773) (.lf 17611221 17611221))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.lf 21314939 21458569) (.spT (.lf 20120669 20120669) (.lf 21294124 21448161))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.lf 26403086 26403086) (.lf 31421086 31421086)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15080232 15080232) (.lf 17590582 17590582)) (.spT (.lf 15058809 15058809) (.lf 17570065 17570065))) (.spC (.spT (.lf 20100931 20100931) (.lf 21278182 21429886)) (.spT (.lf 20081321 20081321) (.lf 21257412 21409117)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15037503 15037503) (.lf 17549671 17549671)) (.spT (.lf 15016313 15016313) (.lf 17529397 17529397))) (.spC (.spT (.lf 20061839 20061839) (.lf 21236704 21388357)) (.spT (.lf 20042482 20042482) (.lf 21226339 21377993)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26368115 26368115) (.lf 31389720 31389720)) (.spT (.lf 26333709 26333709) (.lf 31358960 31358960))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p9 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14995237 14995237) (.lf 17509244 17509244)) (.spT (.lf 14974276 14974276) (.lf 17489211 17489211))) (.spC (.spT (.lf 20023251 20023251) (.lf 21200663 21353576)) (.spT (.lf 20004145 20004145) (.lf 21179959 21332873)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p10 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14953428 14953428) (.lf 17469295 17469295)) (.spT (.lf 14932693 14932693) (.lf 17449498 17449498))) (.spC (.spT (.lf 19985163 19985163) (.lf 21169607 21320024)) (.spT (.lf 19966303 19966303) (.lf 21148933 21309687)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p11 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26299858 26299858) (.lf 31328799 31328799)) (.spT (.lf 26266557 26266557) (.lf 31299228 31299228))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p12 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14912069 14912069) (.lf 17429817 17429817)) (.spT (.lf 14891556 14891556) (.lf 17410253 17410253))) (.spC (.spT (.lf 19947566 19947566) (.lf 21133718 21278858)) (.spT (.lf 19928949 19928949) (.lf 21113060 21258199)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p13 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14871154 14871154) (.lf 17390804 17390804)) (.spT (.lf 14850861 14850861) (.lf 17371469 17371469))) (.spC (.spT (.lf 19910454 19910454) (.lf 21092401 21247809)) (.spT (.lf 19892077 19892077) (.lf 21071783 21227191)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_162_p14 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26233797 26233797) (.lf 31270241 31270241)) (.spT (.lf 26201571 26201571) (.lf 31241828 31241828))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_162 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15172601 15172601) (.lf 16368521 16483292)) (.spT (.lf 15161621 15161621) (.lf 16360533 16467315))) (.lf 21434051 21434051)) (.spT (.spC (.spT (.lf 15150673 15150673) (.lf 16344602 16459383)) (.spT (.lf 15139754 15139754) (.lf 16336622 16451402))) (.lf 21332651 21494669))) (.spC (.spT (.lf 26447606 26447606) (.lf 31461160 31461160)) (.spT (.lf 26429690 26429690) (.lf 31445014 31445014)))) (.spT (.spT (.spC (.spC (.spT (.lf 15128865 15128865) (.lf 16328653 16435580)) (.spT (.lf 15118006 15118006) (.lf 16312714 16427611))) (.spT (.lf 15101773 15101773) (.lf 17611221 17611221))) (.spC (.lf 21314939 21458569) (.spT (.lf 20120669 20120669) (.lf 21294124 21448161)))) (.spT (.lf 26403086 26403086) (.lf 31421086 31421086)))) (.spT (.spC (.spT (.spC (.spT (.lf 15080232 15080232) (.lf 17590582 17590582)) (.spT (.lf 15058809 15058809) (.lf 17570065 17570065))) (.spC (.spT (.lf 20100931 20100931) (.lf 21278182 21429886)) (.spT (.lf 20081321 20081321) (.lf 21257412 21409117)))) (.spT (.spC (.spT (.lf 15037503 15037503) (.lf 17549671 17549671)) (.spT (.lf 15016313 15016313) (.lf 17529397 17529397))) (.spC (.spT (.lf 20061839 20061839) (.lf 21236704 21388357)) (.spT (.lf 20042482 20042482) (.lf 21226339 21377993))))) (.spC (.spT (.lf 26368115 26368115) (.lf 31389720 31389720)) (.spT (.lf 26333709 26333709) (.lf 31358960 31358960))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14995237 14995237) (.lf 17509244 17509244)) (.spT (.lf 14974276 14974276) (.lf 17489211 17489211))) (.spC (.spT (.lf 20023251 20023251) (.lf 21200663 21353576)) (.spT (.lf 20004145 20004145) (.lf 21179959 21332873)))) (.spT (.spC (.spT (.lf 14953428 14953428) (.lf 17469295 17469295)) (.spT (.lf 14932693 14932693) (.lf 17449498 17449498))) (.spC (.spT (.lf 19985163 19985163) (.lf 21169607 21320024)) (.spT (.lf 19966303 19966303) (.lf 21148933 21309687))))) (.spC (.spT (.lf 26299858 26299858) (.lf 31328799 31328799)) (.spT (.lf 26266557 26266557) (.lf 31299228 31299228)))) (.spT (.spC (.spT (.spC (.spT (.lf 14912069 14912069) (.lf 17429817 17429817)) (.spT (.lf 14891556 14891556) (.lf 17410253 17410253))) (.spC (.spT (.lf 19947566 19947566) (.lf 21133718 21278858)) (.spT (.lf 19928949 19928949) (.lf 21113060 21258199)))) (.spT (.spC (.spT (.lf 14871154 14871154) (.lf 17390804 17390804)) (.spT (.lf 14850861 14850861) (.lf 17371469 17371469))) (.spC (.spT (.lf 19910454 19910454) (.lf 21092401 21247809)) (.spT (.lf 19892077 19892077) (.lf 21071783 21227191))))) (.spC (.spT (.lf 26233797 26233797) (.lf 31270241 31270241)) (.spT (.lf 26201571 26201571) (.lf 31241828 31241828)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩) (by decide +kernel) c4_B0a_sub_162_p0 c4_B0a_sub_162_p1) c4_B0a_sub_162_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0a_sub_162_p3 c4_B0a_sub_162_p4) c4_B0a_sub_162_p5)) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩) (by decide +kernel) c4_B0a_sub_162_p6 c4_B0a_sub_162_p7) c4_B0a_sub_162_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩) (by decide +kernel) c4_B0a_sub_162_p9 c4_B0a_sub_162_p10) c4_B0a_sub_162_p11) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩) (by decide +kernel) c4_B0a_sub_162_p12 c4_B0a_sub_162_p13) c4_B0a_sub_162_p14)))

private theorem c4_B0a_sub_163_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14830676 14830676) (.lf 17352248 17352248)) (.spT (.lf 14810600 14810600) (.lf 17333140 17333140))) (.spC (.spT (.lf 19873819 19873819) (.lf 21061653 21206807)) (.spT (.lf 19855680 19855680) (.lf 21041074 21186229)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14790631 14790631) (.lf 17314144 17314144)) (.spT (.lf 14770768 14770768) (.lf 17295259 17295259))) (.spC (.spT (.lf 19837657 19837657) (.lf 21020436 21175819)) (.spT (.lf 19819751 19819751) (.lf 21010167 21155281)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26169873 26169873) (.lf 31213983 31213983)) (.spT (.lf 26138694 26138694) (.lf 31186698 31186698))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14751010 14751010) (.lf 17276485 17276485)) (.spT (.lf 14731358 14731358) (.lf 17257821 17257821))) (.spC (.spT (.lf 19801960 19801960) (.lf 20988116 21137685)) (.spT (.lf 19784284 19784284) (.lf 20977868 21117189)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14711810 14711810) (.lf 17239266 17239266)) (.spT (.lf 14692365 14692365) (.lf 17220819 17220819))) (.spC (.spT (.lf 19766722 19766722) (.lf 20957417 21108178)) (.spT (.lf 19749274 19749274) (.lf 20936951 21087712)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26108029 26108029) (.lf 31159965 31159965)) (.spT (.lf 26077870 26077870) (.lf 31133779 31133779))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14673024 14673024) (.lf 17202480 17202480)) (.spT (.lf 14653784 14653784) (.lf 17184248 17184248))) (.spC (.spT (.lf 19731937 19731937) (.lf 20916584 21064443)) (.spT (.lf 19714713 19714713) (.lf 20906371 21054230)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14634646 14634646) (.lf 17166122 17166122)) (.spT (.lf 14615608 14615608) (.lf 17148102 17148102))) (.spC (.spT (.lf 19697599 19697599) (.lf 20885964 21033773)) (.spT (.lf 19680596 19680596) (.lf 20875771 21023580)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26048211 26048211) (.lf 31108131 31108131)) (.spT (.lf 26019046 26019046) (.lf 31083015 31083015))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p9 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14596671 14596671) (.lf 17130186 17130186)) (.spT (.lf 14577832 14577832) (.lf 17112375 17112375))) (.spC (.spT (.lf 19663702 19663702) (.lf 20854290 21003008)) (.spT (.lf 19646917 19646917) (.lf 20844118 20982662)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p10 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14559093 14559093) (.lf 17094667 17094667)) (.spT (.lf 14540452 14540452) (.lf 17077061 17077061))) (.spC (.spT (.lf 19630241 19630241) (.lf 20829060 20972494)) (.spT (.lf 19613671 19613671) (.lf 20808719 20952153)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_163_p11 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25990368 25990368) (.lf 31058425 31058425)) (.spT (.lf 25962170 25962170) (.lf 31034353 31034353))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_163 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14830676 14830676) (.lf 17352248 17352248)) (.spT (.lf 14810600 14810600) (.lf 17333140 17333140))) (.spC (.spT (.lf 19873819 19873819) (.lf 21061653 21206807)) (.spT (.lf 19855680 19855680) (.lf 21041074 21186229)))) (.spT (.spC (.spT (.lf 14790631 14790631) (.lf 17314144 17314144)) (.spT (.lf 14770768 14770768) (.lf 17295259 17295259))) (.spC (.spT (.lf 19837657 19837657) (.lf 21020436 21175819)) (.spT (.lf 19819751 19819751) (.lf 21010167 21155281))))) (.spC (.spT (.lf 26169873 26169873) (.lf 31213983 31213983)) (.spT (.lf 26138694 26138694) (.lf 31186698 31186698)))) (.spT (.spC (.spT (.spC (.spT (.lf 14751010 14751010) (.lf 17276485 17276485)) (.spT (.lf 14731358 14731358) (.lf 17257821 17257821))) (.spC (.spT (.lf 19801960 19801960) (.lf 20988116 21137685)) (.spT (.lf 19784284 19784284) (.lf 20977868 21117189)))) (.spT (.spC (.spT (.lf 14711810 14711810) (.lf 17239266 17239266)) (.spT (.lf 14692365 14692365) (.lf 17220819 17220819))) (.spC (.spT (.lf 19766722 19766722) (.lf 20957417 21108178)) (.spT (.lf 19749274 19749274) (.lf 20936951 21087712))))) (.spC (.spT (.lf 26108029 26108029) (.lf 31159965 31159965)) (.spT (.lf 26077870 26077870) (.lf 31133779 31133779))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14673024 14673024) (.lf 17202480 17202480)) (.spT (.lf 14653784 14653784) (.lf 17184248 17184248))) (.spC (.spT (.lf 19731937 19731937) (.lf 20916584 21064443)) (.spT (.lf 19714713 19714713) (.lf 20906371 21054230)))) (.spT (.spC (.spT (.lf 14634646 14634646) (.lf 17166122 17166122)) (.spT (.lf 14615608 14615608) (.lf 17148102 17148102))) (.spC (.spT (.lf 19697599 19697599) (.lf 20885964 21033773)) (.spT (.lf 19680596 19680596) (.lf 20875771 21023580))))) (.spC (.spT (.lf 26048211 26048211) (.lf 31108131 31108131)) (.spT (.lf 26019046 26019046) (.lf 31083015 31083015)))) (.spT (.spC (.spT (.spC (.spT (.lf 14596671 14596671) (.lf 17130186 17130186)) (.spT (.lf 14577832 14577832) (.lf 17112375 17112375))) (.spC (.spT (.lf 19663702 19663702) (.lf 20854290 21003008)) (.spT (.lf 19646917 19646917) (.lf 20844118 20982662)))) (.spT (.spC (.spT (.lf 14559093 14559093) (.lf 17094667 17094667)) (.spT (.lf 14540452 14540452) (.lf 17077061 17077061))) (.spC (.spT (.lf 19630241 19630241) (.lf 20829060 20972494)) (.spT (.lf 19613671 19613671) (.lf 20808719 20952153))))) (.spC (.spT (.lf 25990368 25990368) (.lf 31058425 31058425)) (.spT (.lf 25962170 25962170) (.lf 31034353 31034353)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩) (by decide +kernel) c4_B0a_sub_163_p0 c4_B0a_sub_163_p1) c4_B0a_sub_163_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩) (by decide +kernel) c4_B0a_sub_163_p3 c4_B0a_sub_163_p4) c4_B0a_sub_163_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩) (by decide +kernel) c4_B0a_sub_163_p6 c4_B0a_sub_163_p7) c4_B0a_sub_163_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩) (by decide +kernel) c4_B0a_sub_163_p9 c4_B0a_sub_163_p10) c4_B0a_sub_163_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15172601 15172601) (.lf 16368521 16483292)) (.spT (.lf 15161621 15161621) (.lf 16360533 16467315))) (.lf 21434051 21434051)) (.spT (.spC (.spT (.lf 15150673 15150673) (.lf 16344602 16459383)) (.spT (.lf 15139754 15139754) (.lf 16336622 16451402))) (.lf 21332651 21494669))) (.spC (.spT (.lf 26447606 26447606) (.lf 31461160 31461160)) (.spT (.lf 26429690 26429690) (.lf 31445014 31445014)))) (.spT (.spT (.spC (.spC (.spT (.lf 15128865 15128865) (.lf 16328653 16435580)) (.spT (.lf 15118006 15118006) (.lf 16312714 16427611))) (.spT (.lf 15101773 15101773) (.lf 17611221 17611221))) (.spC (.lf 21314939 21458569) (.spT (.lf 20120669 20120669) (.lf 21294124 21448161)))) (.spT (.lf 26403086 26403086) (.lf 31421086 31421086)))) (.spT (.spC (.spT (.spC (.spT (.lf 15080232 15080232) (.lf 17590582 17590582)) (.spT (.lf 15058809 15058809) (.lf 17570065 17570065))) (.spC (.spT (.lf 20100931 20100931) (.lf 21278182 21429886)) (.spT (.lf 20081321 20081321) (.lf 21257412 21409117)))) (.spT (.spC (.spT (.lf 15037503 15037503) (.lf 17549671 17549671)) (.spT (.lf 15016313 15016313) (.lf 17529397 17529397))) (.spC (.spT (.lf 20061839 20061839) (.lf 21236704 21388357)) (.spT (.lf 20042482 20042482) (.lf 21226339 21377993))))) (.spC (.spT (.lf 26368115 26368115) (.lf 31389720 31389720)) (.spT (.lf 26333709 26333709) (.lf 31358960 31358960))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14995237 14995237) (.lf 17509244 17509244)) (.spT (.lf 14974276 14974276) (.lf 17489211 17489211))) (.spC (.spT (.lf 20023251 20023251) (.lf 21200663 21353576)) (.spT (.lf 20004145 20004145) (.lf 21179959 21332873)))) (.spT (.spC (.spT (.lf 14953428 14953428) (.lf 17469295 17469295)) (.spT (.lf 14932693 14932693) (.lf 17449498 17449498))) (.spC (.spT (.lf 19985163 19985163) (.lf 21169607 21320024)) (.spT (.lf 19966303 19966303) (.lf 21148933 21309687))))) (.spC (.spT (.lf 26299858 26299858) (.lf 31328799 31328799)) (.spT (.lf 26266557 26266557) (.lf 31299228 31299228)))) (.spT (.spC (.spT (.spC (.spT (.lf 14912069 14912069) (.lf 17429817 17429817)) (.spT (.lf 14891556 14891556) (.lf 17410253 17410253))) (.spC (.spT (.lf 19947566 19947566) (.lf 21133718 21278858)) (.spT (.lf 19928949 19928949) (.lf 21113060 21258199)))) (.spT (.spC (.spT (.lf 14871154 14871154) (.lf 17390804 17390804)) (.spT (.lf 14850861 14850861) (.lf 17371469 17371469))) (.spC (.spT (.lf 19910454 19910454) (.lf 21092401 21247809)) (.spT (.lf 19892077 19892077) (.lf 21071783 21227191))))) (.spC (.spT (.lf 26233797 26233797) (.lf 31270241 31270241)) (.spT (.lf 26201571 26201571) (.lf 31241828 31241828)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14830676 14830676) (.lf 17352248 17352248)) (.spT (.lf 14810600 14810600) (.lf 17333140 17333140))) (.spC (.spT (.lf 19873819 19873819) (.lf 21061653 21206807)) (.spT (.lf 19855680 19855680) (.lf 21041074 21186229)))) (.spT (.spC (.spT (.lf 14790631 14790631) (.lf 17314144 17314144)) (.spT (.lf 14770768 14770768) (.lf 17295259 17295259))) (.spC (.spT (.lf 19837657 19837657) (.lf 21020436 21175819)) (.spT (.lf 19819751 19819751) (.lf 21010167 21155281))))) (.spC (.spT (.lf 26169873 26169873) (.lf 31213983 31213983)) (.spT (.lf 26138694 26138694) (.lf 31186698 31186698)))) (.spT (.spC (.spT (.spC (.spT (.lf 14751010 14751010) (.lf 17276485 17276485)) (.spT (.lf 14731358 14731358) (.lf 17257821 17257821))) (.spC (.spT (.lf 19801960 19801960) (.lf 20988116 21137685)) (.spT (.lf 19784284 19784284) (.lf 20977868 21117189)))) (.spT (.spC (.spT (.lf 14711810 14711810) (.lf 17239266 17239266)) (.spT (.lf 14692365 14692365) (.lf 17220819 17220819))) (.spC (.spT (.lf 19766722 19766722) (.lf 20957417 21108178)) (.spT (.lf 19749274 19749274) (.lf 20936951 21087712))))) (.spC (.spT (.lf 26108029 26108029) (.lf 31159965 31159965)) (.spT (.lf 26077870 26077870) (.lf 31133779 31133779))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14673024 14673024) (.lf 17202480 17202480)) (.spT (.lf 14653784 14653784) (.lf 17184248 17184248))) (.spC (.spT (.lf 19731937 19731937) (.lf 20916584 21064443)) (.spT (.lf 19714713 19714713) (.lf 20906371 21054230)))) (.spT (.spC (.spT (.lf 14634646 14634646) (.lf 17166122 17166122)) (.spT (.lf 14615608 14615608) (.lf 17148102 17148102))) (.spC (.spT (.lf 19697599 19697599) (.lf 20885964 21033773)) (.spT (.lf 19680596 19680596) (.lf 20875771 21023580))))) (.spC (.spT (.lf 26048211 26048211) (.lf 31108131 31108131)) (.spT (.lf 26019046 26019046) (.lf 31083015 31083015)))) (.spT (.spC (.spT (.spC (.spT (.lf 14596671 14596671) (.lf 17130186 17130186)) (.spT (.lf 14577832 14577832) (.lf 17112375 17112375))) (.spC (.spT (.lf 19663702 19663702) (.lf 20854290 21003008)) (.spT (.lf 19646917 19646917) (.lf 20844118 20982662)))) (.spT (.spC (.spT (.lf 14559093 14559093) (.lf 17094667 17094667)) (.spT (.lf 14540452 14540452) (.lf 17077061 17077061))) (.spC (.spT (.lf 19630241 19630241) (.lf 20829060 20972494)) (.spT (.lf 19613671 19613671) (.lf 20808719 20952153))))) (.spC (.spT (.lf 25990368 25990368) (.lf 31058425 31058425)) (.spT (.lf 25962170 25962170) (.lf 31034353 31034353)))))) = true) :=
  ⟨c4_B0a_sub_162, c4_B0a_sub_163⟩

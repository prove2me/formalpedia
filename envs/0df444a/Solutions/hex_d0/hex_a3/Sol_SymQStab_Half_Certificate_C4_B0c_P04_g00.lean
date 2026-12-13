-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:49.507693+00:00
-- url     : https://prove2.me/submissions/15221e5f-fa1e-4dea-b447-cc3c457b5bea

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_67_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10751960 10751960) (.lf 13423791 13423791)) (.spT (.lf 10734439 10734439) (.lf 13407544 13407544))) (.spC (.spT (.lf 16095623 16095623) (.lf 17210641 17647789)) (.spT (.lf 16080648 16080648) (.lf 17202250 17639397)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10717001 10717001) (.lf 13391377 13391377)) (.spT (.lf 10699644 10699644) (.lf 13375290 13375290))) (.spC (.spT (.lf 16065752 16065752) (.lf 17185442 17614811)) (.spT (.lf 16050936 16050936) (.lf 17168684 17598053)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22769296 22769296) (.lf 25106231 25777526)) (.spT (.lf 22745861 22745861) (.lf 25081725 25753020))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10682369 10682369) (.lf 13359284 13359284)) (.spT (.lf 10665174 10665174) (.lf 13343356 13343356))) (.spC (.spT (.lf 16036198 16036198) (.lf 17158362 17588528)) (.spT (.lf 16021539 16021539) (.lf 17141589 17571756)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10648058 10648058) (.lf 13327507 13327507)) (.spT (.lf 10631023 10631023) (.lf 13311737 13311737))) (.spC (.spT (.lf 16006957 16006957) (.lf 17135037 17556090)) (.spT (.lf 15992451 15992451) (.lf 17118353 17547747)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22722731 22722731) (.lf 28077828 28077828)) (.spT (.lf 22699899 22699899) (.lf 28060063 28060063))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10614066 10614066) (.lf 13296044 13296044)) (.spT (.lf 10597187 10597187) (.lf 13280428 13280428))) (.spC (.spT (.lf 15978023 15978023) (.lf 17100412 17529209)) (.spT (.lf 15963670 15963670) (.lf 17092066 17512517)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10580386 10580386) (.lf 13264889 13264889)) (.spT (.lf 10563662 10563662) (.lf 13249426 13249426))) (.spC (.spT (.lf 15949393 15949393) (.lf 17075411 17504698)) (.spT (.lf 15935190 15935190) (.lf 17067077 17488031)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22677363 22677363) (.lf 28042583 28042583)) (.spT (.lf 22655117 22655117) (.lf 28025385 28025385))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10547015 10547015) (.lf 13234039 13234039)) (.spT (.lf 10530444 10530444) (.lf 13218726 13218726))) (.spC (.spT (.lf 15921062 15921062) (.lf 17050394 17478004)) (.spT (.lf 15907008 15907008) (.lf 17042077 17461370)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10513949 10513949) (.lf 13203488 13203488)) (.spT (.lf 10497529 10497529) (.lf 13188324 13188324))) (.spC (.spT (.lf 15893027 15893027) (.lf 17025426 17443874)) (.spT (.lf 15879119 15879119) (.lf 17017125 17435573)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_67_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22633158 22633158) (.lf 28008463 28008463)) (.spT (.lf 22611481 22611481) (.lf 27991816 27991816))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_67 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10751960 10751960) (.lf 13423791 13423791)) (.spT (.lf 10734439 10734439) (.lf 13407544 13407544))) (.spC (.spT (.lf 16095623 16095623) (.lf 17210641 17647789)) (.spT (.lf 16080648 16080648) (.lf 17202250 17639397)))) (.spT (.spC (.spT (.lf 10717001 10717001) (.lf 13391377 13391377)) (.spT (.lf 10699644 10699644) (.lf 13375290 13375290))) (.spC (.spT (.lf 16065752 16065752) (.lf 17185442 17614811)) (.spT (.lf 16050936 16050936) (.lf 17168684 17598053))))) (.spC (.spT (.lf 22769296 22769296) (.lf 25106231 25777526)) (.spT (.lf 22745861 22745861) (.lf 25081725 25753020)))) (.spT (.spC (.spT (.spC (.spT (.lf 10682369 10682369) (.lf 13359284 13359284)) (.spT (.lf 10665174 10665174) (.lf 13343356 13343356))) (.spC (.spT (.lf 16036198 16036198) (.lf 17158362 17588528)) (.spT (.lf 16021539 16021539) (.lf 17141589 17571756)))) (.spT (.spC (.spT (.lf 10648058 10648058) (.lf 13327507 13327507)) (.spT (.lf 10631023 10631023) (.lf 13311737 13311737))) (.spC (.spT (.lf 16006957 16006957) (.lf 17135037 17556090)) (.spT (.lf 15992451 15992451) (.lf 17118353 17547747))))) (.spC (.spT (.lf 22722731 22722731) (.lf 28077828 28077828)) (.spT (.lf 22699899 22699899) (.lf 28060063 28060063))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10614066 10614066) (.lf 13296044 13296044)) (.spT (.lf 10597187 10597187) (.lf 13280428 13280428))) (.spC (.spT (.lf 15978023 15978023) (.lf 17100412 17529209)) (.spT (.lf 15963670 15963670) (.lf 17092066 17512517)))) (.spT (.spC (.spT (.lf 10580386 10580386) (.lf 13264889 13264889)) (.spT (.lf 10563662 10563662) (.lf 13249426 13249426))) (.spC (.spT (.lf 15949393 15949393) (.lf 17075411 17504698)) (.spT (.lf 15935190 15935190) (.lf 17067077 17488031))))) (.spC (.spT (.lf 22677363 22677363) (.lf 28042583 28042583)) (.spT (.lf 22655117 22655117) (.lf 28025385 28025385)))) (.spT (.spC (.spT (.spC (.spT (.lf 10547015 10547015) (.lf 13234039 13234039)) (.spT (.lf 10530444 10530444) (.lf 13218726 13218726))) (.spC (.spT (.lf 15921062 15921062) (.lf 17050394 17478004)) (.spT (.lf 15907008 15907008) (.lf 17042077 17461370)))) (.spT (.spC (.spT (.lf 10513949 10513949) (.lf 13203488 13203488)) (.spT (.lf 10497529 10497529) (.lf 13188324 13188324))) (.spC (.spT (.lf 15893027 15893027) (.lf 17025426 17443874)) (.spT (.lf 15879119 15879119) (.lf 17017125 17435573))))) (.spC (.spT (.lf 22633158 22633158) (.lf 28008463 28008463)) (.spT (.lf 22611481 22611481) (.lf 27991816 27991816)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩) (by decide +kernel) c4_B0c_sub_67_p0 c4_B0c_sub_67_p1) c4_B0c_sub_67_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩) (by decide +kernel) c4_B0c_sub_67_p3 c4_B0c_sub_67_p4) c4_B0c_sub_67_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩) (by decide +kernel) c4_B0c_sub_67_p6 c4_B0c_sub_67_p7) c4_B0c_sub_67_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩) (by decide +kernel) c4_B0c_sub_67_p9 c4_B0c_sub_67_p10) c4_B0c_sub_67_p11)))

private theorem c4_B0c_sub_68_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10481183 10481183) (.lf 13173233 13173233)) (.spT (.lf 10464912 10464912) (.lf 13158215 13158215))) (.spC (.spT (.lf 15865283 15865283) (.lf 17000595 17419262)) (.spT (.lf 15851519 15851519) (.lf 16984025 17402692)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10448714 10448714) (.lf 13143270 13143270)) (.spT (.lf 10432589 10432589) (.lf 13128397 13128397))) (.spC (.spT (.lf 15837826 15837826) (.lf 16973580 17392832)) (.spT (.lf 15824204 15824204) (.lf 16956996 17376248)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22590084 22590084) (.lf 27975438 27975438)) (.spT (.lf 22568961 22568961) (.lf 27959325 27959325))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10416537 10416537) (.lf 13113595 13113595)) (.spT (.lf 10400558 10400558) (.lf 13098865 13098865))) (.spC (.spT (.lf 15810653 15810653) (.lf 16948890 17365694)) (.spT (.lf 15797172 15797172) (.lf 16932330 17349135)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10384649 10384649) (.lf 13084204 13084204)) (.spT (.lf 10368812 10368812) (.lf 13069614 13069614))) (.spC (.spT (.lf 15783760 15783760) (.lf 16924147 17339964)) (.spT (.lf 15770416 15770416) (.lf 16907619 17331700)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22548110 22548110) (.lf 27943475 27943475)) (.spT (.lf 22527526 22527526) (.lf 27927884 27927884))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10353046 10353046) (.lf 13055094 13055094)) (.spT (.lf 10337350 10337350) (.lf 13040643 13040643))) (.spC (.spT (.lf 15757142 15757142) (.lf 16899420 17316294)) (.spT (.lf 15743935 15743935) (.lf 16882933 17299807)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10321724 10321724) (.lf 13026260 13026260)) (.spT (.lf 10306167 10306167) (.lf 13011946 13011946))) (.spC (.spT (.lf 15730796 15730796) (.lf 16874689 17290600)) (.spT (.lf 15717725 15717725) (.lf 16858226 17274137)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22507206 22507206) (.lf 27912547 27912547)) (.spT (.lf 22487146 22487146) (.lf 27897462 27897462))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10290679 10290679) (.lf 12997699 12997699)) (.spT (.lf 10275260 10275260) (.lf 12983520 12983520))) (.spC (.spT (.lf 15704720 15704720) (.lf 16849990 17265996)) (.spT (.lf 15691781 15691781) (.lf 16833551 17249557)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10259908 10259908) (.lf 12969408 12969408)) (.spT (.lf 10244624 10244624) (.lf 12955362 12955362))) (.spC (.spT (.lf 15678908 15678908) (.lf 16825284 17241153)) (.spT (.lf 15666100 15666100) (.lf 16808877 17224746)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_68_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22467343 22467343) (.lf 27882624 27882624)) (.spT (.lf 22447793 22447793) (.lf 27868031 27868031))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_68 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10481183 10481183) (.lf 13173233 13173233)) (.spT (.lf 10464912 10464912) (.lf 13158215 13158215))) (.spC (.spT (.lf 15865283 15865283) (.lf 17000595 17419262)) (.spT (.lf 15851519 15851519) (.lf 16984025 17402692)))) (.spT (.spC (.spT (.lf 10448714 10448714) (.lf 13143270 13143270)) (.spT (.lf 10432589 10432589) (.lf 13128397 13128397))) (.spC (.spT (.lf 15837826 15837826) (.lf 16973580 17392832)) (.spT (.lf 15824204 15824204) (.lf 16956996 17376248))))) (.spC (.spT (.lf 22590084 22590084) (.lf 27975438 27975438)) (.spT (.lf 22568961 22568961) (.lf 27959325 27959325)))) (.spT (.spC (.spT (.spC (.spT (.lf 10416537 10416537) (.lf 13113595 13113595)) (.spT (.lf 10400558 10400558) (.lf 13098865 13098865))) (.spC (.spT (.lf 15810653 15810653) (.lf 16948890 17365694)) (.spT (.lf 15797172 15797172) (.lf 16932330 17349135)))) (.spT (.spC (.spT (.lf 10384649 10384649) (.lf 13084204 13084204)) (.spT (.lf 10368812 10368812) (.lf 13069614 13069614))) (.spC (.spT (.lf 15783760 15783760) (.lf 16924147 17339964)) (.spT (.lf 15770416 15770416) (.lf 16907619 17331700))))) (.spC (.spT (.lf 22548110 22548110) (.lf 27943475 27943475)) (.spT (.lf 22527526 22527526) (.lf 27927884 27927884))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10353046 10353046) (.lf 13055094 13055094)) (.spT (.lf 10337350 10337350) (.lf 13040643 13040643))) (.spC (.spT (.lf 15757142 15757142) (.lf 16899420 17316294)) (.spT (.lf 15743935 15743935) (.lf 16882933 17299807)))) (.spT (.spC (.spT (.lf 10321724 10321724) (.lf 13026260 13026260)) (.spT (.lf 10306167 10306167) (.lf 13011946 13011946))) (.spC (.spT (.lf 15730796 15730796) (.lf 16874689 17290600)) (.spT (.lf 15717725 15717725) (.lf 16858226 17274137))))) (.spC (.spT (.lf 22507206 22507206) (.lf 27912547 27912547)) (.spT (.lf 22487146 22487146) (.lf 27897462 27897462)))) (.spT (.spC (.spT (.spC (.spT (.lf 10290679 10290679) (.lf 12997699 12997699)) (.spT (.lf 10275260 10275260) (.lf 12983520 12983520))) (.spC (.spT (.lf 15704720 15704720) (.lf 16849990 17265996)) (.spT (.lf 15691781 15691781) (.lf 16833551 17249557)))) (.spT (.spC (.spT (.lf 10259908 10259908) (.lf 12969408 12969408)) (.spT (.lf 10244624 10244624) (.lf 12955362 12955362))) (.spC (.spT (.lf 15678908 15678908) (.lf 16825284 17241153)) (.spT (.lf 15666100 15666100) (.lf 16808877 17224746))))) (.spC (.spT (.lf 22467343 22467343) (.lf 27882624 27882624)) (.spT (.lf 22447793 22447793) (.lf 27868031 27868031)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩) (by decide +kernel) c4_B0c_sub_68_p0 c4_B0c_sub_68_p1) c4_B0c_sub_68_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩) (by decide +kernel) c4_B0c_sub_68_p3 c4_B0c_sub_68_p4) c4_B0c_sub_68_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩) (by decide +kernel) c4_B0c_sub_68_p6 c4_B0c_sub_68_p7) c4_B0c_sub_68_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩) (by decide +kernel) c4_B0c_sub_68_p9 c4_B0c_sub_68_p10) c4_B0c_sub_68_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10751960 10751960) (.lf 13423791 13423791)) (.spT (.lf 10734439 10734439) (.lf 13407544 13407544))) (.spC (.spT (.lf 16095623 16095623) (.lf 17210641 17647789)) (.spT (.lf 16080648 16080648) (.lf 17202250 17639397)))) (.spT (.spC (.spT (.lf 10717001 10717001) (.lf 13391377 13391377)) (.spT (.lf 10699644 10699644) (.lf 13375290 13375290))) (.spC (.spT (.lf 16065752 16065752) (.lf 17185442 17614811)) (.spT (.lf 16050936 16050936) (.lf 17168684 17598053))))) (.spC (.spT (.lf 22769296 22769296) (.lf 25106231 25777526)) (.spT (.lf 22745861 22745861) (.lf 25081725 25753020)))) (.spT (.spC (.spT (.spC (.spT (.lf 10682369 10682369) (.lf 13359284 13359284)) (.spT (.lf 10665174 10665174) (.lf 13343356 13343356))) (.spC (.spT (.lf 16036198 16036198) (.lf 17158362 17588528)) (.spT (.lf 16021539 16021539) (.lf 17141589 17571756)))) (.spT (.spC (.spT (.lf 10648058 10648058) (.lf 13327507 13327507)) (.spT (.lf 10631023 10631023) (.lf 13311737 13311737))) (.spC (.spT (.lf 16006957 16006957) (.lf 17135037 17556090)) (.spT (.lf 15992451 15992451) (.lf 17118353 17547747))))) (.spC (.spT (.lf 22722731 22722731) (.lf 28077828 28077828)) (.spT (.lf 22699899 22699899) (.lf 28060063 28060063))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10614066 10614066) (.lf 13296044 13296044)) (.spT (.lf 10597187 10597187) (.lf 13280428 13280428))) (.spC (.spT (.lf 15978023 15978023) (.lf 17100412 17529209)) (.spT (.lf 15963670 15963670) (.lf 17092066 17512517)))) (.spT (.spC (.spT (.lf 10580386 10580386) (.lf 13264889 13264889)) (.spT (.lf 10563662 10563662) (.lf 13249426 13249426))) (.spC (.spT (.lf 15949393 15949393) (.lf 17075411 17504698)) (.spT (.lf 15935190 15935190) (.lf 17067077 17488031))))) (.spC (.spT (.lf 22677363 22677363) (.lf 28042583 28042583)) (.spT (.lf 22655117 22655117) (.lf 28025385 28025385)))) (.spT (.spC (.spT (.spC (.spT (.lf 10547015 10547015) (.lf 13234039 13234039)) (.spT (.lf 10530444 10530444) (.lf 13218726 13218726))) (.spC (.spT (.lf 15921062 15921062) (.lf 17050394 17478004)) (.spT (.lf 15907008 15907008) (.lf 17042077 17461370)))) (.spT (.spC (.spT (.lf 10513949 10513949) (.lf 13203488 13203488)) (.spT (.lf 10497529 10497529) (.lf 13188324 13188324))) (.spC (.spT (.lf 15893027 15893027) (.lf 17025426 17443874)) (.spT (.lf 15879119 15879119) (.lf 17017125 17435573))))) (.spC (.spT (.lf 22633158 22633158) (.lf 28008463 28008463)) (.spT (.lf 22611481 22611481) (.lf 27991816 27991816)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10481183 10481183) (.lf 13173233 13173233)) (.spT (.lf 10464912 10464912) (.lf 13158215 13158215))) (.spC (.spT (.lf 15865283 15865283) (.lf 17000595 17419262)) (.spT (.lf 15851519 15851519) (.lf 16984025 17402692)))) (.spT (.spC (.spT (.lf 10448714 10448714) (.lf 13143270 13143270)) (.spT (.lf 10432589 10432589) (.lf 13128397 13128397))) (.spC (.spT (.lf 15837826 15837826) (.lf 16973580 17392832)) (.spT (.lf 15824204 15824204) (.lf 16956996 17376248))))) (.spC (.spT (.lf 22590084 22590084) (.lf 27975438 27975438)) (.spT (.lf 22568961 22568961) (.lf 27959325 27959325)))) (.spT (.spC (.spT (.spC (.spT (.lf 10416537 10416537) (.lf 13113595 13113595)) (.spT (.lf 10400558 10400558) (.lf 13098865 13098865))) (.spC (.spT (.lf 15810653 15810653) (.lf 16948890 17365694)) (.spT (.lf 15797172 15797172) (.lf 16932330 17349135)))) (.spT (.spC (.spT (.lf 10384649 10384649) (.lf 13084204 13084204)) (.spT (.lf 10368812 10368812) (.lf 13069614 13069614))) (.spC (.spT (.lf 15783760 15783760) (.lf 16924147 17339964)) (.spT (.lf 15770416 15770416) (.lf 16907619 17331700))))) (.spC (.spT (.lf 22548110 22548110) (.lf 27943475 27943475)) (.spT (.lf 22527526 22527526) (.lf 27927884 27927884))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10353046 10353046) (.lf 13055094 13055094)) (.spT (.lf 10337350 10337350) (.lf 13040643 13040643))) (.spC (.spT (.lf 15757142 15757142) (.lf 16899420 17316294)) (.spT (.lf 15743935 15743935) (.lf 16882933 17299807)))) (.spT (.spC (.spT (.lf 10321724 10321724) (.lf 13026260 13026260)) (.spT (.lf 10306167 10306167) (.lf 13011946 13011946))) (.spC (.spT (.lf 15730796 15730796) (.lf 16874689 17290600)) (.spT (.lf 15717725 15717725) (.lf 16858226 17274137))))) (.spC (.spT (.lf 22507206 22507206) (.lf 27912547 27912547)) (.spT (.lf 22487146 22487146) (.lf 27897462 27897462)))) (.spT (.spC (.spT (.spC (.spT (.lf 10290679 10290679) (.lf 12997699 12997699)) (.spT (.lf 10275260 10275260) (.lf 12983520 12983520))) (.spC (.spT (.lf 15704720 15704720) (.lf 16849990 17265996)) (.spT (.lf 15691781 15691781) (.lf 16833551 17249557)))) (.spT (.spC (.spT (.lf 10259908 10259908) (.lf 12969408 12969408)) (.spT (.lf 10244624 10244624) (.lf 12955362 12955362))) (.spC (.spT (.lf 15678908 15678908) (.lf 16825284 17241153)) (.spT (.lf 15666100 15666100) (.lf 16808877 17224746))))) (.spC (.spT (.lf 22467343 22467343) (.lf 27882624 27882624)) (.spT (.lf 22447793 22447793) (.lf 27868031 27868031)))))) = true) :=
  ⟨c4_B0c_sub_67, c4_B0c_sub_68⟩

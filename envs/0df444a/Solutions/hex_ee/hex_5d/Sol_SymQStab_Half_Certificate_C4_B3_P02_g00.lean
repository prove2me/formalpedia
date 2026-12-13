-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:02.516687+00:00
-- url     : https://prove2.me/submissions/23072b3d-6401-4928-8a8d-4c7ebdf5f3dd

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

private theorem c4_B3_sub_43_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11439313 11439313) (.lf 11614983 13890878)) (.spT (.lf 11420673 11420673) (.lf 11598002 13873897))) (.lf 14165344 16961880)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11402120 11402120) (.lf 11581566 13848804)) (.spT (.lf 11383653 11383653) (.lf 11570289 13831889))) (.lf 14144594 16920380)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24412614 29277382) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11365273 11365273) (.lf 11553340 13812174)) (.spT (.lf 11346979 11346979) (.lf 11536458 13789664))) (.lf 14116994 16883384)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11328770 11328770) (.lf 11519520 13771163)) (.spT (.lf 11310645 11310645) (.lf 11508287 13754314))) (.lf 14089395 16841985)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24353071 29196448) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11292604 11292604) (.lf 11491410 13730533)) (.spT (.lf 11274646 11274646) (.lf 11480204 13713725))) (.lf 14055014 16805067)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11256771 11256771) (.lf 11463308 13695258)) (.spT (.lf 11238978 11238978) (.lf 11446532 13672890))) (.lf 14027482 16763770)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p8 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24293644 29115616) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p9 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11221267 11221267) (.lf 11429822 13656081)) (.spT (.lf 11203636 11203636) (.lf 11418649 13633735))) (.lf 14013851 16737808)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p10 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11186087 11186087) (.lf 11407411 13615330)) (.spT (.lf 11168617 11168617) (.lf 11385109 13598604))) (.lf 13986372 16696591)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p11 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24321076 29112909) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p12 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11151226 11151226) (.lf 11370103 13575530)) (.spT (.lf 11133915 11133915) (.lf 11364562 13558907))) (.lf 13966694 16674219)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p13 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11116682 11116682) (.lf 11348035 13543875)) (.spT (.lf 11099526 11099526) (.lf 11331461 13521776))) (.lf 13926014 16633540)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p14 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24336661 29107332) (.lf 24336661 29107332)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p15 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11082448 11082448) (.lf 11320352 13505546)) (.spT (.lf 11065447 11065447) (.lf 11303794 13483469))) (.lf 13912361 16603221)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p16 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11048521 11048521) (.lf 11287310 13465464)) (.spT (.lf 11031672 11031672) (.lf 11276293 13448938))) (.lf 13885295 16562620)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p17 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24289152 29039129) (.lf 24289152 29039129)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p18 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11014898 11014898) (.lf 11265316 13432388)) (.spT (.lf 10998198 10998198) (.lf 11254325 13415903))) (.lf 13851477 16522002)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p19 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10981573 10981573) (.lf 11232384 13393443)) (.spT (.lf 10965022 10965022) (.lf 11221410 13376981))) (.lf 13831227 16495001)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p20 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24229996 28968124) (.lf 24229996 28968124)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p21 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10948544 10948544) (.lf 11204996 13356291)) (.spT (.lf 10932139 10932139) (.lf 11194043 13345338))) (.lf 13804246 16461909)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p22 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10915806 10915806) (.lf 11183112 13323189)) (.spT (.lf 10899544 10899544) (.lf 11166714 13306791))) (.lf 13777284 16428207)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_43_p23 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24194538 28903298) (.lf 24194538 28903298)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_43 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11439313 11439313) (.lf 11614983 13890878)) (.spT (.lf 11420673 11420673) (.lf 11598002 13873897))) (.lf 14165344 16961880)) (.spT (.spC (.spT (.lf 11402120 11402120) (.lf 11581566 13848804)) (.spT (.lf 11383653 11383653) (.lf 11570289 13831889))) (.lf 14144594 16920380))) (.lf 24412614 29277382)) (.spT (.spC (.spT (.spC (.spT (.lf 11365273 11365273) (.lf 11553340 13812174)) (.spT (.lf 11346979 11346979) (.lf 11536458 13789664))) (.lf 14116994 16883384)) (.spT (.spC (.spT (.lf 11328770 11328770) (.lf 11519520 13771163)) (.spT (.lf 11310645 11310645) (.lf 11508287 13754314))) (.lf 14089395 16841985))) (.lf 24353071 29196448))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11292604 11292604) (.lf 11491410 13730533)) (.spT (.lf 11274646 11274646) (.lf 11480204 13713725))) (.lf 14055014 16805067)) (.spT (.spC (.spT (.lf 11256771 11256771) (.lf 11463308 13695258)) (.spT (.lf 11238978 11238978) (.lf 11446532 13672890))) (.lf 14027482 16763770))) (.lf 24293644 29115616)) (.spT (.spC (.spT (.spC (.spT (.lf 11221267 11221267) (.lf 11429822 13656081)) (.spT (.lf 11203636 11203636) (.lf 11418649 13633735))) (.lf 14013851 16737808)) (.spT (.spC (.spT (.lf 11186087 11186087) (.lf 11407411 13615330)) (.spT (.lf 11168617 11168617) (.lf 11385109 13598604))) (.lf 13986372 16696591))) (.lf 24321076 29112909)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11151226 11151226) (.lf 11370103 13575530)) (.spT (.lf 11133915 11133915) (.lf 11364562 13558907))) (.lf 13966694 16674219)) (.spT (.spC (.spT (.lf 11116682 11116682) (.lf 11348035 13543875)) (.spT (.lf 11099526 11099526) (.lf 11331461 13521776))) (.lf 13926014 16633540))) (.spC (.lf 24336661 29107332) (.lf 24336661 29107332))) (.spT (.spC (.spT (.spC (.spT (.lf 11082448 11082448) (.lf 11320352 13505546)) (.spT (.lf 11065447 11065447) (.lf 11303794 13483469))) (.lf 13912361 16603221)) (.spT (.spC (.spT (.lf 11048521 11048521) (.lf 11287310 13465464)) (.spT (.lf 11031672 11031672) (.lf 11276293 13448938))) (.lf 13885295 16562620))) (.spC (.lf 24289152 29039129) (.lf 24289152 29039129)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11014898 11014898) (.lf 11265316 13432388)) (.spT (.lf 10998198 10998198) (.lf 11254325 13415903))) (.lf 13851477 16522002)) (.spT (.spC (.spT (.lf 10981573 10981573) (.lf 11232384 13393443)) (.spT (.lf 10965022 10965022) (.lf 11221410 13376981))) (.lf 13831227 16495001))) (.spC (.lf 24229996 28968124) (.lf 24229996 28968124))) (.spT (.spC (.spT (.spC (.spT (.lf 10948544 10948544) (.lf 11204996 13356291)) (.spT (.lf 10932139 10932139) (.lf 11194043 13345338))) (.lf 13804246 16461909)) (.spT (.spC (.spT (.lf 10915806 10915806) (.lf 11183112 13323189)) (.spT (.lf 10899544 10899544) (.lf 11166714 13306791))) (.lf 13777284 16428207))) (.spC (.lf 24194538 28903298) (.lf 24194538 28903298)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩) (by decide +kernel) c4_B3_sub_43_p0 c4_B3_sub_43_p1) c4_B3_sub_43_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩) (by decide +kernel) c4_B3_sub_43_p3 c4_B3_sub_43_p4) c4_B3_sub_43_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩) (by decide +kernel) c4_B3_sub_43_p6 c4_B3_sub_43_p7) c4_B3_sub_43_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩) (by decide +kernel) c4_B3_sub_43_p9 c4_B3_sub_43_p10) c4_B3_sub_43_p11))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩) (by decide +kernel) c4_B3_sub_43_p12 c4_B3_sub_43_p13) c4_B3_sub_43_p14) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩) (by decide +kernel) c4_B3_sub_43_p15 c4_B3_sub_43_p16) c4_B3_sub_43_p17)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩) (by decide +kernel) c4_B3_sub_43_p18 c4_B3_sub_43_p19) c4_B3_sub_43_p20) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩) (by decide +kernel) c4_B3_sub_43_p21 c4_B3_sub_43_p22) c4_B3_sub_43_p23))))

private theorem c4_B3_sub_44_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10883355 10883355) (.lf 11158195 13285161)) (.spT (.lf 10867236 10867236) (.lf 11141897 13274296))) (.lf 13759196 16391614)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10851187 10851187) (.lf 11125536 13252188)) (.spT (.lf 10835209 10835209) (.lf 11114693 13235922))) (.lf 13732296 16357989)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24139154 28838148) (.lf 24139154 28838148)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10819300 10819300) (.lf 11103096 13216297)) (.spT (.lf 10803461 10803461) (.lf 11086784 13199985))) (.lf 13705502 16332324)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10787689 10787689) (.lf 11070493 13182130)) (.spT (.lf 10771987 10771987) (.lf 11070493 13171276))) (.lf 13678654 16292053)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24092053 28761284) (.lf 24092053 28761284)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10756352 10756352) (.lf 11038049 13147064)) (.spT (.lf 10740784 10740784) (.lf 11038049 13125378))) (.lf 13665362 16264808)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10725283 10725283) (.lf 11028372 13119891)) (.spT (.lf 10709849 10709849) (.lf 11006937 13098456))) (.lf 17965306 17965306)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p8 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24045044 28703010) (.lf 24045044 28703010)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p9 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10694481 10694481) (.lf 10988898 13072155)) (.spT (.lf 10679178 10679178) (.lf 10988898 13072155))) (.lf 17941083 17941083)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p10 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10663941 10663941) (.lf 10979452 13049764)) (.spT (.lf 10648768 10648768) (.lf 10958092 13028403))) (.lf 17917112 17917112)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_44_p11 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23744493 23744493) (.lf 24098178 28738796)) (.spT (.lf 23725725 23725725) (.lf 24086383 28715205))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_44 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10883355 10883355) (.lf 11158195 13285161)) (.spT (.lf 10867236 10867236) (.lf 11141897 13274296))) (.lf 13759196 16391614)) (.spT (.spC (.spT (.lf 10851187 10851187) (.lf 11125536 13252188)) (.spT (.lf 10835209 10835209) (.lf 11114693 13235922))) (.lf 13732296 16357989))) (.spC (.lf 24139154 28838148) (.lf 24139154 28838148))) (.spT (.spC (.spT (.spC (.spT (.lf 10819300 10819300) (.lf 11103096 13216297)) (.spT (.lf 10803461 10803461) (.lf 11086784 13199985))) (.lf 13705502 16332324)) (.spT (.spC (.spT (.lf 10787689 10787689) (.lf 11070493 13182130)) (.spT (.lf 10771987 10771987) (.lf 11070493 13171276))) (.lf 13678654 16292053))) (.spC (.lf 24092053 28761284) (.lf 24092053 28761284)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10756352 10756352) (.lf 11038049 13147064)) (.spT (.lf 10740784 10740784) (.lf 11038049 13125378))) (.lf 13665362 16264808)) (.spT (.spC (.spT (.lf 10725283 10725283) (.lf 11028372 13119891)) (.spT (.lf 10709849 10709849) (.lf 11006937 13098456))) (.lf 17965306 17965306))) (.spC (.lf 24045044 28703010) (.lf 24045044 28703010))) (.spT (.spC (.spT (.spC (.spT (.lf 10694481 10694481) (.lf 10988898 13072155)) (.spT (.lf 10679178 10679178) (.lf 10988898 13072155))) (.lf 17941083 17941083)) (.spT (.spC (.spT (.lf 10663941 10663941) (.lf 10979452 13049764)) (.spT (.lf 10648768 10648768) (.lf 10958092 13028403))) (.lf 17917112 17917112))) (.spC (.spT (.lf 23744493 23744493) (.lf 24098178 28738796)) (.spT (.lf 23725725 23725725) (.lf 24086383 28715205)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩) (by decide +kernel) c4_B3_sub_44_p0 c4_B3_sub_44_p1) c4_B3_sub_44_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩) (by decide +kernel) c4_B3_sub_44_p3 c4_B3_sub_44_p4) c4_B3_sub_44_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩) (by decide +kernel) c4_B3_sub_44_p6 c4_B3_sub_44_p7) c4_B3_sub_44_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩) (by decide +kernel) c4_B3_sub_44_p9 c4_B3_sub_44_p10) c4_B3_sub_44_p11)))

private theorem c4_B3_sub_45_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10633660 10633660) (.lf 10942053 13017078)) (.spT (.lf 10618616 10618616) (.lf 10931388 12995749))) (.lf 17893388 17893388)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10603635 10603635) (.lf 10920765 12979515)) (.spT (.lf 10588718 10588718) (.lf 10910121 12968871))) (.lf 17869909 17869909)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23707195 23707195) (.lf 24074800 28691936)) (.spT (.lf 23688902 23688902) (.lf 24074800 28668403))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10573864 10573864) (.lf 10899466 12954704)) (.spT (.lf 10559072 10559072) (.lf 10888833 12938753))) (.lf 17846672 17846672)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10544342 10544342) (.lf 10878220 12918496)) (.spT (.lf 10529673 10529673) (.lf 10862300 12902576))) (.lf 17823673 17823673)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23670842 23670842) (.lf 24051289 28651625)) (.spT (.lf 23653012 23653012) (.lf 24039534 28628115))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10515066 10515066) (.lf 10851698 12889790)) (.spT (.lf 10500520 10500520) (.lf 10835809 12873902))) (.lf 17800910 17800910)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10486035 10486035) (.lf 10825228 12861232)) (.spT (.lf 10471609 10471609) (.lf 10814646 12840068))) (.lf 17778379 17778379)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p8 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23635409 23635409) (.lf 24027824 28607818)) (.spT (.lf 23618030 23618030) (.lf 24027824 28596086))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p9 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10457244 10457244) (.lf 10804103 12827881)) (.spT (.lf 10442937 10442937) (.lf 10788253 12806748))) (.lf 17756077 17756077)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p10 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10428690 10428690) (.lf 10777707 12797188)) (.spT (.lf 10414502 10414502) (.lf 10767162 12776097))) (.lf 17734003 17734003)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_45_p11 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23600873 23600873) (.lf 24016092 28573705)) (.spT (.lf 23583934 23583934) (.lf 24004377 28561990))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_45 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10633660 10633660) (.lf 10942053 13017078)) (.spT (.lf 10618616 10618616) (.lf 10931388 12995749))) (.lf 17893388 17893388)) (.spT (.spC (.spT (.lf 10603635 10603635) (.lf 10920765 12979515)) (.spT (.lf 10588718 10588718) (.lf 10910121 12968871))) (.lf 17869909 17869909))) (.spC (.spT (.lf 23707195 23707195) (.lf 24074800 28691936)) (.spT (.lf 23688902 23688902) (.lf 24074800 28668403)))) (.spT (.spC (.spT (.spC (.spT (.lf 10573864 10573864) (.lf 10899466 12954704)) (.spT (.lf 10559072 10559072) (.lf 10888833 12938753))) (.lf 17846672 17846672)) (.spT (.spC (.spT (.lf 10544342 10544342) (.lf 10878220 12918496)) (.spT (.lf 10529673 10529673) (.lf 10862300 12902576))) (.lf 17823673 17823673))) (.spC (.spT (.lf 23670842 23670842) (.lf 24051289 28651625)) (.spT (.lf 23653012 23653012) (.lf 24039534 28628115))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10515066 10515066) (.lf 10851698 12889790)) (.spT (.lf 10500520 10500520) (.lf 10835809 12873902))) (.lf 17800910 17800910)) (.spT (.spC (.spT (.lf 10486035 10486035) (.lf 10825228 12861232)) (.spT (.lf 10471609 10471609) (.lf 10814646 12840068))) (.lf 17778379 17778379))) (.spC (.spT (.lf 23635409 23635409) (.lf 24027824 28607818)) (.spT (.lf 23618030 23618030) (.lf 24027824 28596086)))) (.spT (.spC (.spT (.spC (.spT (.lf 10457244 10457244) (.lf 10804103 12827881)) (.spT (.lf 10442937 10442937) (.lf 10788253 12806748))) (.lf 17756077 17756077)) (.spT (.spC (.spT (.lf 10428690 10428690) (.lf 10777707 12797188)) (.spT (.lf 10414502 10414502) (.lf 10767162 12776097))) (.lf 17734003 17734003))) (.spC (.spT (.lf 23600873 23600873) (.lf 24016092 28573705)) (.spT (.lf 23583934 23583934) (.lf 24004377 28561990)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩) (by decide +kernel) c4_B3_sub_45_p0 c4_B3_sub_45_p1) c4_B3_sub_45_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩) (by decide +kernel) c4_B3_sub_45_p3 c4_B3_sub_45_p4) c4_B3_sub_45_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) c4_B3_sub_45_p6 c4_B3_sub_45_p7) c4_B3_sub_45_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) c4_B3_sub_45_p9 c4_B3_sub_45_p10) c4_B3_sub_45_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11439313 11439313) (.lf 11614983 13890878)) (.spT (.lf 11420673 11420673) (.lf 11598002 13873897))) (.lf 14165344 16961880)) (.spT (.spC (.spT (.lf 11402120 11402120) (.lf 11581566 13848804)) (.spT (.lf 11383653 11383653) (.lf 11570289 13831889))) (.lf 14144594 16920380))) (.lf 24412614 29277382)) (.spT (.spC (.spT (.spC (.spT (.lf 11365273 11365273) (.lf 11553340 13812174)) (.spT (.lf 11346979 11346979) (.lf 11536458 13789664))) (.lf 14116994 16883384)) (.spT (.spC (.spT (.lf 11328770 11328770) (.lf 11519520 13771163)) (.spT (.lf 11310645 11310645) (.lf 11508287 13754314))) (.lf 14089395 16841985))) (.lf 24353071 29196448))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11292604 11292604) (.lf 11491410 13730533)) (.spT (.lf 11274646 11274646) (.lf 11480204 13713725))) (.lf 14055014 16805067)) (.spT (.spC (.spT (.lf 11256771 11256771) (.lf 11463308 13695258)) (.spT (.lf 11238978 11238978) (.lf 11446532 13672890))) (.lf 14027482 16763770))) (.lf 24293644 29115616)) (.spT (.spC (.spT (.spC (.spT (.lf 11221267 11221267) (.lf 11429822 13656081)) (.spT (.lf 11203636 11203636) (.lf 11418649 13633735))) (.lf 14013851 16737808)) (.spT (.spC (.spT (.lf 11186087 11186087) (.lf 11407411 13615330)) (.spT (.lf 11168617 11168617) (.lf 11385109 13598604))) (.lf 13986372 16696591))) (.lf 24321076 29112909)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11151226 11151226) (.lf 11370103 13575530)) (.spT (.lf 11133915 11133915) (.lf 11364562 13558907))) (.lf 13966694 16674219)) (.spT (.spC (.spT (.lf 11116682 11116682) (.lf 11348035 13543875)) (.spT (.lf 11099526 11099526) (.lf 11331461 13521776))) (.lf 13926014 16633540))) (.spC (.lf 24336661 29107332) (.lf 24336661 29107332))) (.spT (.spC (.spT (.spC (.spT (.lf 11082448 11082448) (.lf 11320352 13505546)) (.spT (.lf 11065447 11065447) (.lf 11303794 13483469))) (.lf 13912361 16603221)) (.spT (.spC (.spT (.lf 11048521 11048521) (.lf 11287310 13465464)) (.spT (.lf 11031672 11031672) (.lf 11276293 13448938))) (.lf 13885295 16562620))) (.spC (.lf 24289152 29039129) (.lf 24289152 29039129)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11014898 11014898) (.lf 11265316 13432388)) (.spT (.lf 10998198 10998198) (.lf 11254325 13415903))) (.lf 13851477 16522002)) (.spT (.spC (.spT (.lf 10981573 10981573) (.lf 11232384 13393443)) (.spT (.lf 10965022 10965022) (.lf 11221410 13376981))) (.lf 13831227 16495001))) (.spC (.lf 24229996 28968124) (.lf 24229996 28968124))) (.spT (.spC (.spT (.spC (.spT (.lf 10948544 10948544) (.lf 11204996 13356291)) (.spT (.lf 10932139 10932139) (.lf 11194043 13345338))) (.lf 13804246 16461909)) (.spT (.spC (.spT (.lf 10915806 10915806) (.lf 11183112 13323189)) (.spT (.lf 10899544 10899544) (.lf 11166714 13306791))) (.lf 13777284 16428207))) (.spC (.lf 24194538 28903298) (.lf 24194538 28903298)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10883355 10883355) (.lf 11158195 13285161)) (.spT (.lf 10867236 10867236) (.lf 11141897 13274296))) (.lf 13759196 16391614)) (.spT (.spC (.spT (.lf 10851187 10851187) (.lf 11125536 13252188)) (.spT (.lf 10835209 10835209) (.lf 11114693 13235922))) (.lf 13732296 16357989))) (.spC (.lf 24139154 28838148) (.lf 24139154 28838148))) (.spT (.spC (.spT (.spC (.spT (.lf 10819300 10819300) (.lf 11103096 13216297)) (.spT (.lf 10803461 10803461) (.lf 11086784 13199985))) (.lf 13705502 16332324)) (.spT (.spC (.spT (.lf 10787689 10787689) (.lf 11070493 13182130)) (.spT (.lf 10771987 10771987) (.lf 11070493 13171276))) (.lf 13678654 16292053))) (.spC (.lf 24092053 28761284) (.lf 24092053 28761284)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10756352 10756352) (.lf 11038049 13147064)) (.spT (.lf 10740784 10740784) (.lf 11038049 13125378))) (.lf 13665362 16264808)) (.spT (.spC (.spT (.lf 10725283 10725283) (.lf 11028372 13119891)) (.spT (.lf 10709849 10709849) (.lf 11006937 13098456))) (.lf 17965306 17965306))) (.spC (.lf 24045044 28703010) (.lf 24045044 28703010))) (.spT (.spC (.spT (.spC (.spT (.lf 10694481 10694481) (.lf 10988898 13072155)) (.spT (.lf 10679178 10679178) (.lf 10988898 13072155))) (.lf 17941083 17941083)) (.spT (.spC (.spT (.lf 10663941 10663941) (.lf 10979452 13049764)) (.spT (.lf 10648768 10648768) (.lf 10958092 13028403))) (.lf 17917112 17917112))) (.spC (.spT (.lf 23744493 23744493) (.lf 24098178 28738796)) (.spT (.lf 23725725 23725725) (.lf 24086383 28715205)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10633660 10633660) (.lf 10942053 13017078)) (.spT (.lf 10618616 10618616) (.lf 10931388 12995749))) (.lf 17893388 17893388)) (.spT (.spC (.spT (.lf 10603635 10603635) (.lf 10920765 12979515)) (.spT (.lf 10588718 10588718) (.lf 10910121 12968871))) (.lf 17869909 17869909))) (.spC (.spT (.lf 23707195 23707195) (.lf 24074800 28691936)) (.spT (.lf 23688902 23688902) (.lf 24074800 28668403)))) (.spT (.spC (.spT (.spC (.spT (.lf 10573864 10573864) (.lf 10899466 12954704)) (.spT (.lf 10559072 10559072) (.lf 10888833 12938753))) (.lf 17846672 17846672)) (.spT (.spC (.spT (.lf 10544342 10544342) (.lf 10878220 12918496)) (.spT (.lf 10529673 10529673) (.lf 10862300 12902576))) (.lf 17823673 17823673))) (.spC (.spT (.lf 23670842 23670842) (.lf 24051289 28651625)) (.spT (.lf 23653012 23653012) (.lf 24039534 28628115))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10515066 10515066) (.lf 10851698 12889790)) (.spT (.lf 10500520 10500520) (.lf 10835809 12873902))) (.lf 17800910 17800910)) (.spT (.spC (.spT (.lf 10486035 10486035) (.lf 10825228 12861232)) (.spT (.lf 10471609 10471609) (.lf 10814646 12840068))) (.lf 17778379 17778379))) (.spC (.spT (.lf 23635409 23635409) (.lf 24027824 28607818)) (.spT (.lf 23618030 23618030) (.lf 24027824 28596086)))) (.spT (.spC (.spT (.spC (.spT (.lf 10457244 10457244) (.lf 10804103 12827881)) (.spT (.lf 10442937 10442937) (.lf 10788253 12806748))) (.lf 17756077 17756077)) (.spT (.spC (.spT (.lf 10428690 10428690) (.lf 10777707 12797188)) (.spT (.lf 10414502 10414502) (.lf 10767162 12776097))) (.lf 17734003 17734003))) (.spC (.spT (.lf 23600873 23600873) (.lf 24016092 28573705)) (.spT (.lf 23583934 23583934) (.lf 24004377 28561990)))))) = true) :=
  ⟨c4_B3_sub_43, c4_B3_sub_44, c4_B3_sub_45⟩

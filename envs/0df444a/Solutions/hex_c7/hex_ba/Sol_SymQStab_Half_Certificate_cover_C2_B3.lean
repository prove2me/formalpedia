-- Prove2me | solution 1 for SymQStab.Half.Certificate.cover_C2_B3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:58.127458+00:00
-- url     : https://prove2.me/submissions/0e771259-4c6d-457c-baf8-4b89c28caffc


/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Adapted the released assembly to use the registered certificate lemmas.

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
import Theorems.hex_6d.hex_b6.Thm_SymQStab_Half_Certificate_C2_B3_P16_g00
import Theorems.hex_cb.hex_98.Thm_SymQStab_Half_Certificate_C2_B3_P16_g01
import Theorems.hex_e5.hex_bd.Thm_SymQStab_Half_Certificate_C2_B3_P15_g00
import Theorems.hex_dd.hex_50.Thm_SymQStab_Half_Certificate_C2_B3_P15_g01
import Definitions.hex_0a.hex_6e.Def_YuHalf_Cert_Data_C2_B3_P00
import Definitions.hex_52.hex_f8.Def_YuHalf_Cert_Data_C2_B3_P01
import Definitions.hex_21.hex_34.Def_YuHalf_Cert_Data_C2_B3_P02
import Definitions.hex_ca.hex_3e.Def_YuHalf_Cert_Data_C2_B3_P03
import Definitions.hex_84.hex_22.Def_YuHalf_Cert_Data_C2_B3_P04
import Definitions.hex_bc.hex_84.Def_YuHalf_Cert_Data_C2_B3_P05
import Definitions.hex_bd.hex_df.Def_YuHalf_Cert_Data_C2_B3_P06
import Definitions.hex_6d.hex_a2.Def_YuHalf_Cert_Data_C2_B3_P07
import Definitions.hex_1f.hex_eb.Def_YuHalf_Cert_Data_C2_B3_P08
import Definitions.hex_55.hex_dd.Def_YuHalf_Cert_Data_C2_B3_P09
import Definitions.hex_c0.hex_1e.Def_YuHalf_Cert_Data_C2_B3_P10
import Definitions.hex_dd.hex_44.Def_YuHalf_Cert_Data_C2_B3_P11
import Definitions.hex_ef.hex_2d.Def_YuHalf_Cert_Data_C2_B3_P12
import Definitions.hex_ba.hex_e4.Def_YuHalf_Cert_Data_C2_B3_P13
import Definitions.hex_41.hex_b2.Def_YuHalf_Cert_Data_C2_B3_P14
import Definitions.hex_b3.hex_02.Def_YuHalf_Cert_Data_C2_B3_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert.Check2Eval YuHalf.Cert.Data

theorem solution : C2BandHolds bandC2_B3 where
  ok1    := by decide +kernel
  reg2   := (C2Cover.spZ (C2Cover.spZ (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_0) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_1) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_2) (C2Cover.tree _ c2_B3_sub_3))) (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_4) (C2Cover.tree _ c2_B3_sub_5)) (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_6) (C2Cover.tree _ c2_B3_sub_7)) (C2Cover.tree _ c2_B3_sub_8)) (C2Cover.tree _ c2_B3_sub_9))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_10) (C2Cover.tree _ c2_B3_sub_11))) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_12) (C2Cover.tree _ c2_B3_sub_13)) (C2Cover.tree _ c2_B3_sub_14))))) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_15) (C2Cover.tree _ c2_B3_sub_16)) (C2Cover.tree _ c2_B3_sub_17))) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_18) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_19) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_20) (C2Cover.tree _ c2_B3_sub_21)) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_22) (C2Cover.tree _ c2_B3_sub_23)) (C2Cover.tree _ c2_B3_sub_24))))) (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_25) (C2Cover.tree _ c2_B3_sub_26)) (C2Cover.tree _ c2_B3_sub_27)) (C2Cover.tree _ c2_B3_sub_28)) (C2Cover.tree _ c2_B3_sub_29)))) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_30) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_31) (C2Cover.tree _ c2_B3_sub_32)) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_33) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_34) (C2Cover.tree _ c2_B3_sub_35))) (C2Cover.tree _ c2_B3_sub_36)))) (C2Cover.spX (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_37) (C2Cover.tree _ c2_B3_sub_38)) (C2Cover.tree _ c2_B3_sub_39)) (C2Cover.tree _ c2_B3_sub_40)) (C2Cover.tree _ c2_B3_sub_41)))) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_42) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_43) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_44) (C2Cover.tree _ c2_B3_sub_45))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_46) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_47) (C2Cover.tree _ c2_B3_sub_48))))) (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_49) (C2Cover.tree _ c2_B3_sub_50)) (C2Cover.tree _ c2_B3_sub_51)) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_52) (C2Cover.tree _ c2_B3_sub_53)) (C2Cover.tree _ c2_B3_sub_54))) (C2Cover.tree _ c2_B3_sub_55)))) (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_56) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_57) (C2Cover.tree _ c2_B3_sub_58)) (C2Cover.tree _ c2_B3_sub_59))) (C2Cover.tree _ c2_B3_sub_60)) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_61) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_62) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_63) (C2Cover.tree _ c2_B3_sub_64)) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_65) (C2Cover.tree _ c2_B3_sub_66))))) (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_67) (C2Cover.tree _ c2_B3_sub_68)) (C2Cover.tree _ c2_B3_sub_69)) (C2Cover.tree _ c2_B3_sub_70)) (C2Cover.tree _ c2_B3_sub_71)))) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_72) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_73) (C2Cover.tree _ c2_B3_sub_74)) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_75) (C2Cover.tree _ c2_B3_sub_76)) (C2Cover.tree _ c2_B3_sub_77)))) (C2Cover.spX (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_78) (C2Cover.tree _ c2_B3_sub_79)) (C2Cover.tree _ c2_B3_sub_80)) (C2Cover.tree _ c2_B3_sub_81)))) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_82) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_83) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_84) (C2Cover.tree _ c2_B3_sub_85))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_86) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_87) (C2Cover.tree _ c2_B3_sub_88))))) (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_89) (C2Cover.tree _ c2_B3_sub_90)) (C2Cover.tree _ c2_B3_sub_91)) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_92) (C2Cover.tree _ c2_B3_sub_93))) (C2Cover.tree _ c2_B3_sub_94))))) (C2Cover.spZ (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_95) (C2Cover.tree _ c2_B3_sub_96)) (C2Cover.tree _ c2_B3_sub_97)) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_98) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_99) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_100) (C2Cover.tree _ c2_B3_sub_101)) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_102) (C2Cover.tree _ c2_B3_sub_103))))) (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_104) (C2Cover.tree _ c2_B3_sub_105)) (C2Cover.tree _ c2_B3_sub_106)) (C2Cover.tree _ c2_B3_sub_107)))) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_108) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_109) (C2Cover.tree _ c2_B3_sub_110)) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_111) (C2Cover.tree _ c2_B3_sub_112)))) (C2Cover.spX (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_113) (C2Cover.tree _ c2_B3_sub_114)) (C2Cover.tree _ c2_B3_sub_115)) (C2Cover.tree _ c2_B3_sub_116)))) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_117) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_118) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_119) (C2Cover.tree _ c2_B3_sub_120))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_121) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_122) (C2Cover.tree _ c2_B3_sub_123))))) (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_124) (C2Cover.tree _ c2_B3_sub_125)) (C2Cover.tree _ c2_B3_sub_126)) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_127) (C2Cover.tree _ c2_B3_sub_128))) (C2Cover.tree _ c2_B3_sub_129)))) (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.tree _ c2_B3_sub_130) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_131) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_132) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_133) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_134) (C2Cover.tree _ c2_B3_sub_135))))) (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_136) (C2Cover.tree _ c2_B3_sub_137)) (C2Cover.tree _ c2_B3_sub_138)) (C2Cover.tree _ c2_B3_sub_139)))) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_140) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_141) (C2Cover.tree _ c2_B3_sub_142)) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_143) (C2Cover.tree _ c2_B3_sub_144)))) (C2Cover.spX (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_145) (C2Cover.tree _ c2_B3_sub_146)) (C2Cover.tree _ c2_B3_sub_147)) (C2Cover.tree _ c2_B3_sub_148)))) (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_149) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_150) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_151) (C2Cover.tree _ c2_B3_sub_152))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_153) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_154) (C2Cover.tree _ c2_B3_sub_155))))) (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_156) (C2Cover.tree _ c2_B3_sub_157)) (C2Cover.tree _ c2_B3_sub_158)) (C2Cover.tree _ c2_B3_sub_159))))))
  reg3ab := ⟨(C2Cover.spZ (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_160) (C2Cover.tree _ c2_B3_sub_161)) (C2Cover.tree _ c2_B3_sub_162)) (C2Cover.tree _ c2_B3_sub_163)) (C2Cover.tree _ c2_B3_sub_164)) (C2Cover.tree _ c2_B3_sub_165)) (C2Cover.tree _ c2_B3_sub_166)) (C2Cover.tree _ c2_B3_sub_167)) (C2Cover.tree _ c2_B3_sub_168)) (C2Cover.tree _ c2_B3_sub_169)) (C2Cover.tree _ c2_B3_sub_170)) (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_171) (C2Cover.tree _ c2_B3_sub_172)) (C2Cover.tree _ c2_B3_sub_173)) (C2Cover.tree _ c2_B3_sub_174)) (C2Cover.tree _ c2_B3_sub_175))) (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_176) (C2Cover.tree _ c2_B3_sub_177)) (C2Cover.tree _ c2_B3_sub_178)) (C2Cover.tree _ c2_B3_sub_179)) (C2Cover.tree _ c2_B3_sub_180)) (C2Cover.tree _ c2_B3_sub_181))) (C2Cover.tree _ c2_B3_sub_182)) (C2Cover.tree _ c2_B3_sub_183)) (C2Cover.tree _ c2_B3_sub_184)) (C2Cover.tree _ c2_B3_sub_185)) (C2Cover.tree _ c2_B3_sub_186)) (C2Cover.tree _ c2_B3_sub_187)) (C2Cover.tree _ c2_B3_sub_188)) (C2Cover.tree _ c2_B3_sub_189)) (C2Cover.tree _ c2_B3_sub_190)) (C2Cover.tree _ c2_B3_sub_191)) (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spY (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_192) (C2Cover.tree _ c2_B3_sub_193)) (C2Cover.tree _ c2_B3_sub_194)) (C2Cover.tree _ c2_B3_sub_195)) (C2Cover.tree _ c2_B3_sub_196)) (C2Cover.tree _ c2_B3_sub_197)) (C2Cover.tree _ c2_B3_sub_198)) (C2Cover.tree _ c2_B3_sub_199)) (C2Cover.tree _ c2_B3_sub_200)) (C2Cover.tree _ c2_B3_sub_201)) (C2Cover.tree _ c2_B3_sub_202)) (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_203) (C2Cover.tree _ c2_B3_sub_204)) (C2Cover.tree _ c2_B3_sub_205)) (C2Cover.tree _ c2_B3_sub_206))) (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_207) (C2Cover.tree _ c2_B3_sub_208)) (C2Cover.tree _ c2_B3_sub_209)) (C2Cover.tree _ c2_B3_sub_210)) (C2Cover.tree _ c2_B3_sub_211))) (C2Cover.tree _ c2_B3_sub_212)) (C2Cover.tree _ c2_B3_sub_213)) (C2Cover.tree _ c2_B3_sub_214)) (C2Cover.tree _ c2_B3_sub_215)) (C2Cover.tree _ c2_B3_sub_216)) (C2Cover.tree _ c2_B3_sub_217)) (C2Cover.tree _ c2_B3_sub_218)) (C2Cover.tree _ c2_B3_sub_219)) (C2Cover.tree _ c2_B3_sub_220)) (C2Cover.tree _ c2_B3_sub_221))), (C2Cover.tree _ c2_B3_sub_222)⟩
  reg3c  := (C2Cover.spX (C2Cover.tree _ c2_B3_sub_223) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_224) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_225) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_226) (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_227) (C2Cover.tree _ c2_B3_sub_228)) (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_229) (C2Cover.tree _ c2_B3_sub_230)) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_231) (C2Cover.tree _ c2_B3_sub_232)) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_233) (C2Cover.tree _ c2_B3_sub_234)))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_235) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_236) (C2Cover.tree _ c2_B3_sub_237)) (C2Cover.tree _ c2_B3_sub_238))))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_239) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_240) (C2Cover.tree _ c2_B3_sub_241)) (C2Cover.tree _ c2_B3_sub_242))))))))
  reg4a0 := (C2Cover.tree _ c2_B3_sub_243)
  reg4a1 := (C2Cover.spX (C2Cover.spX (C2Cover.tree _ c2_B3_sub_244) (C2Cover.tree _ c2_B3_sub_245)) (C2Cover.tree _ c2_B3_sub_246))
  reg4a2 := (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_247) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_248) (C2Cover.tree _ c2_B3_sub_249))) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_250) (C2Cover.tree _ c2_B3_sub_251))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_252) (C2Cover.tree _ c2_B3_sub_253))) (C2Cover.tree _ c2_B3_sub_254)) (C2Cover.tree _ c2_B3_sub_255)) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_256) (C2Cover.tree _ c2_B3_sub_257))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_258) (C2Cover.tree _ c2_B3_sub_259)))
  reg4a3 := (C2Cover.tree _ c2_B3_sub_260)
  reg4a4 := (C2Cover.tree _ c2_B3_sub_261)
  reg4b0 := (C2Cover.spY (C2Cover.tree _ c2_B3_sub_262) (C2Cover.tree _ c2_B3_sub_263))
  reg4b1 := (C2Cover.spX (C2Cover.tree _ c2_B3_sub_264) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_265) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_266) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_267) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_268) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_269) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_270) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_271) (C2Cover.tree _ c2_B3_sub_272)) (C2Cover.tree _ c2_B3_sub_273)))))))))
  reg4b2 := (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_274) (C2Cover.tree _ c2_B3_sub_275)) (C2Cover.tree _ c2_B3_sub_276)) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_277) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_278) (C2Cover.tree _ c2_B3_sub_279)) (C2Cover.tree _ c2_B3_sub_280)))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_281) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_282) (C2Cover.tree _ c2_B3_sub_283)))) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_284) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_285) (C2Cover.tree _ c2_B3_sub_286)) (C2Cover.tree _ c2_B3_sub_287)))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_288) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_289) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_290) (C2Cover.tree _ c2_B3_sub_291)) (C2Cover.tree _ c2_B3_sub_292))) (C2Cover.tree _ c2_B3_sub_293)))) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_294) (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_295) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_296) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_297) (C2Cover.tree _ c2_B3_sub_298)))) (C2Cover.tree _ c2_B3_sub_299)) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_300) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_301) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_302) (C2Cover.tree _ c2_B3_sub_303))) (C2Cover.tree _ c2_B3_sub_304)))) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_305) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_306) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_307) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_308) (C2Cover.tree _ c2_B3_sub_309)))) (C2Cover.tree _ c2_B3_sub_310)))))) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_311) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_312) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_313) (C2Cover.tree _ c2_B3_sub_314)) (C2Cover.tree _ c2_B3_sub_315))) (C2Cover.tree _ c2_B3_sub_316)))) (C2Cover.tree _ c2_B3_sub_317)) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_318) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ c2_B3_sub_319) (C2Cover.tree _ c2_B3_sub_320)) (C2Cover.tree _ c2_B3_sub_321)))) (C2Cover.spY (C2Cover.tree _ c2_B3_sub_322) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ c2_B3_sub_323) (C2Cover.spX (C2Cover.tree _ c2_B3_sub_324) (C2Cover.tree _ c2_B3_sub_325))) (C2Cover.tree _ c2_B3_sub_326)))) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.2.1))) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.2.2.1)) (C2Cover.spY (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.2.2.2.1)) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.2.2.2.2.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.2.2.2.2.2.1)))) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.2.2.2.2.2.2.1)))) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.2.2.2.2.2.2.2.1))))) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.2.2.2.2.2.2.2.2.1)) (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.2.2.2.2.2.2.2.2.2.1)) (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g00.2.2.2.2.2.2.2.2.2.2)) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.2.1))))) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.2.2.1))) (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.2.2.2.1)) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.2.2.2.2.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.2.2.2.2.2.1))))) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.2.2.2.2.2.2.1)) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.2.2.2.2.2.2.2.1)) (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.2.2.2.2.2.2.2.2.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.2.2.2.2.2.2.2.2.2.1)))) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P15_g01.2.2.2.2.2.2.2.2.2.2)) (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.1))) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.1)) (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.1))))) (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.2.1)) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.2.2.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.2.2.2.1))))) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.2.2.2.2.1)) (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.2.2.2.2.2.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.2.2.2.2.2.2.1))) (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.2.2.2.2.2.2.2.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.2.2.2.2.2.2.2.2.1)))) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (C2Cover.spX (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g00.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g01.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g01.2.1)))) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g01.2.2.1)) (C2Cover.spX (C2Cover.spY (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g01.2.2.2.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g01.2.2.2.2.1))) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g01.2.2.2.2.2.1))) (C2Cover.spY (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g01.2.2.2.2.2.2.1)) (C2Cover.spX (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g01.2.2.2.2.2.2.2.1)) (C2Cover.tree _ (SymQStab.Half.Certificate.C2_B3_P16_g01.2.2.2.2.2.2.2.2)))))))))))))))))

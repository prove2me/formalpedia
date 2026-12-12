-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P07_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:29:54.929693+00:00
-- url     : https://prove2.me/submissions/3616dd34-e313-43b6-9113-f37bc603774f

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_135_p0 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17167002 17167002) (.lf 23016590 23016590)) (.spT (.lf 17146512 17146512) (.lf 22989119 22989119))) (.spC (.spT (.lf 28866179 28866179) (.lf 30900743 32162508)) (.spT (.lf 28831725 28831725) (.lf 30870537 32117199)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_135_p1 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17126196 17126196) (.lf 22961880 22961880)) (.spT (.lf 17106052 17106052) (.lf 22934872 22934872))) (.spC (.spT (.lf 28797564 28797564) (.lf 30855493 32074301)) (.spT (.lf 28763691 28763691) (.lf 30810273 32029080)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_135_p2 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17086079 17086079) (.lf 22908093 22908093)) (.spT (.lf 17066275 17066275) (.lf 22881541 22881541))) (.spC (.spT (.lf 28730107 28730107) (.lf 30780346 31998553)) (.spT (.lf 28696807 28696807) (.lf 30765309 31953443)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_135_p3 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17046641 17046641) (.lf 22855216 22855216)) (.spT (.lf 17027173 17027173) (.lf 22829115 22829115))) (.spC (.spT (.lf 28663792 28663792) (.lf 30720287 31913558)) (.spT (.lf 28631058 28631058) (.lf 30675264 31868535)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_135_p4 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17007872 17007872) (.lf 22803238 22803238)) (.spT (.lf 16988737 16988737) (.lf 22777582 22777582))) (.spC (.spT (.lf 28598603 28598603) (.lf 30660344 31840927)) (.spT (.lf 28566427 28566427) (.lf 30630387 31795992)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_135_p5 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16969765 16969765) (.lf 22752146 22752146)) (.spT (.lf 16950957 16950957) (.lf 22726928 22726928))) (.spC (.spT (.lf 28534526 28534526) (.lf 30600518 31753513)) (.spT (.lf 28502900 28502900) (.lf 30570621 31723615)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_135_p6 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16932310 16932310) (.lf 22701928 22701928)) (.spT (.lf 16913824 16913824) (.lf 22677143 22677143))) (.spC (.spT (.lf 28471546 28471546) (.lf 30540810 31683963)) (.spT (.lf 28440462 28440462) (.lf 30510970 31639204)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_135_p7 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16895499 16895499) (.lf 22652573 22652573)) (.spT (.lf 16877332 16877332) (.lf 22628216 22628216))) (.spC (.spT (.lf 28409648 28409648) (.lf 30481218 31609043)) (.spT (.lf 28379100 28379100) (.lf 30451437 31564371)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_135 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17167002 17167002) (.lf 23016590 23016590)) (.spT (.lf 17146512 17146512) (.lf 22989119 22989119))) (.spC (.spT (.lf 28866179 28866179) (.lf 30900743 32162508)) (.spT (.lf 28831725 28831725) (.lf 30870537 32117199)))) (.spT (.spC (.spT (.lf 17126196 17126196) (.lf 22961880 22961880)) (.spT (.lf 17106052 17106052) (.lf 22934872 22934872))) (.spC (.spT (.lf 28797564 28797564) (.lf 30855493 32074301)) (.spT (.lf 28763691 28763691) (.lf 30810273 32029080))))) (.spC (.spT (.spC (.spT (.lf 17086079 17086079) (.lf 22908093 22908093)) (.spT (.lf 17066275 17066275) (.lf 22881541 22881541))) (.spC (.spT (.lf 28730107 28730107) (.lf 30780346 31998553)) (.spT (.lf 28696807 28696807) (.lf 30765309 31953443)))) (.spT (.spC (.spT (.lf 17046641 17046641) (.lf 22855216 22855216)) (.spT (.lf 17027173 17027173) (.lf 22829115 22829115))) (.spC (.spT (.lf 28663792 28663792) (.lf 30720287 31913558)) (.spT (.lf 28631058 28631058) (.lf 30675264 31868535)))))) (.spC (.spC (.spT (.spC (.spT (.lf 17007872 17007872) (.lf 22803238 22803238)) (.spT (.lf 16988737 16988737) (.lf 22777582 22777582))) (.spC (.spT (.lf 28598603 28598603) (.lf 30660344 31840927)) (.spT (.lf 28566427 28566427) (.lf 30630387 31795992)))) (.spT (.spC (.spT (.lf 16969765 16969765) (.lf 22752146 22752146)) (.spT (.lf 16950957 16950957) (.lf 22726928 22726928))) (.spC (.spT (.lf 28534526 28534526) (.lf 30600518 31753513)) (.spT (.lf 28502900 28502900) (.lf 30570621 31723615))))) (.spC (.spT (.spC (.spT (.lf 16932310 16932310) (.lf 22701928 22701928)) (.spT (.lf 16913824 16913824) (.lf 22677143 22677143))) (.spC (.spT (.lf 28471546 28471546) (.lf 30540810 31683963)) (.spT (.lf 28440462 28440462) (.lf 30510970 31639204)))) (.spT (.spC (.spT (.lf 16895499 16895499) (.lf 22652573 22652573)) (.spT (.lf 16877332 16877332) (.lf 22628216 22628216))) (.spC (.spT (.lf 28409648 28409648) (.lf 30481218 31609043)) (.spT (.lf 28379100 28379100) (.lf 30451437 31564371))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B2a_sub_135_p0 c4_B2a_sub_135_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B2a_sub_135_p2 c4_B2a_sub_135_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B2a_sub_135_p4 c4_B2a_sub_135_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B2a_sub_135_p6 c4_B2a_sub_135_p7)))

private theorem c4_B2a_sub_136_p0 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16859322 16859322) (.lf 22604070 22604070)) (.spT (.lf 16841470 16841470) (.lf 22580135 22580135))) (.spC (.spT (.lf 28348818 28348818) (.lf 30422963 31526878)) (.spT (.lf 28318799 28318799) (.lf 30408101 31497154)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_136_p1 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16823773 16823773) (.lf 22556408 22556408)) (.spT (.lf 16806232 16806232) (.lf 22532889 22532889))) (.spC (.spT (.lf 28289042 28289042) (.lf 30363601 31457732)) (.spT (.lf 28259546 28259546) (.lf 30348768 31413232)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_136_p2 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16788844 16788844) (.lf 22509576 22509576)) (.spT (.lf 16771608 16771608) (.lf 22486468 22486468))) (.spC (.spT (.lf 28230308 28230308) (.lf 30304391 31383312)) (.spT (.lf 28201327 28201327) (.lf 30274783 31338899)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_136_p3 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16754525 16754525) (.lf 22463564 22463564)) (.spT (.lf 16737593 16737593) (.lf 22440862 22440862))) (.spC (.spT (.lf 28172602 28172602) (.lf 30260022 31311791)) (.spT (.lf 28144130 28144130) (.lf 30230456 31267444)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_136_p4 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16720811 16720811) (.lf 22418361 22418361)) (.spT (.lf 16704178 16704178) (.lf 22396060 22396060))) (.spC (.spT (.lf 28115911 28115911) (.lf 30201078 31243168)) (.spT (.lf 28087943 28087943) (.lf 30171570 31198907)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_136_p5 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16687693 16687693) (.lf 22373958 22373958)) (.spT (.lf 16671355 16671355) (.lf 22352054 22352054))) (.spC (.spT (.lf 28060224 28060224) (.lf 30142149 31171919)) (.spT (.lf 28032752 28032752) (.lf 30112684 31127723)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_136_p6 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16655164 16655164) (.lf 22330346 22330346)) (.spT (.lf 16639119 16639119) (.lf 22308833 22308833))) (.spC (.spT (.lf 28005527 28005527) (.lf 30098002 31097933)) (.spT (.lf 27978547 27978547) (.lf 30083299 31068526)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_136_p7 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16623218 16623218) (.lf 22287514 22287514)) (.spT (.lf 16607461 16607461) (.lf 22266388 22266388))) (.spC (.spT (.lf 27951810 27951810) (.lf 30039275 31029676)) (.spT (.lf 27925314 27925314) (.lf 30024593 31000312)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_136 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16859322 16859322) (.lf 22604070 22604070)) (.spT (.lf 16841470 16841470) (.lf 22580135 22580135))) (.spC (.spT (.lf 28348818 28348818) (.lf 30422963 31526878)) (.spT (.lf 28318799 28318799) (.lf 30408101 31497154)))) (.spT (.spC (.spT (.lf 16823773 16823773) (.lf 22556408 22556408)) (.spT (.lf 16806232 16806232) (.lf 22532889 22532889))) (.spC (.spT (.lf 28289042 28289042) (.lf 30363601 31457732)) (.spT (.lf 28259546 28259546) (.lf 30348768 31413232))))) (.spC (.spT (.spC (.spT (.lf 16788844 16788844) (.lf 22509576 22509576)) (.spT (.lf 16771608 16771608) (.lf 22486468 22486468))) (.spC (.spT (.lf 28230308 28230308) (.lf 30304391 31383312)) (.spT (.lf 28201327 28201327) (.lf 30274783 31338899)))) (.spT (.spC (.spT (.lf 16754525 16754525) (.lf 22463564 22463564)) (.spT (.lf 16737593 16737593) (.lf 22440862 22440862))) (.spC (.spT (.lf 28172602 28172602) (.lf 30260022 31311791)) (.spT (.lf 28144130 28144130) (.lf 30230456 31267444)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16720811 16720811) (.lf 22418361 22418361)) (.spT (.lf 16704178 16704178) (.lf 22396060 22396060))) (.spC (.spT (.lf 28115911 28115911) (.lf 30201078 31243168)) (.spT (.lf 28087943 28087943) (.lf 30171570 31198907)))) (.spT (.spC (.spT (.lf 16687693 16687693) (.lf 22373958 22373958)) (.spT (.lf 16671355 16671355) (.lf 22352054 22352054))) (.spC (.spT (.lf 28060224 28060224) (.lf 30142149 31171919)) (.spT (.lf 28032752 28032752) (.lf 30112684 31127723))))) (.spC (.spT (.spC (.spT (.lf 16655164 16655164) (.lf 22330346 22330346)) (.spT (.lf 16639119 16639119) (.lf 22308833 22308833))) (.spC (.spT (.lf 28005527 28005527) (.lf 30098002 31097933)) (.spT (.lf 27978547 27978547) (.lf 30083299 31068526)))) (.spT (.spC (.spT (.lf 16623218 16623218) (.lf 22287514 22287514)) (.spT (.lf 16607461 16607461) (.lf 22266388 22266388))) (.spC (.spT (.lf 27951810 27951810) (.lf 30039275 31029676)) (.spT (.lf 27925314 27925314) (.lf 30024593 31000312))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B2a_sub_136_p0 c4_B2a_sub_136_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B2a_sub_136_p2 c4_B2a_sub_136_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B2a_sub_136_p4 c4_B2a_sub_136_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B2a_sub_136_p6 c4_B2a_sub_136_p7)))

private theorem c4_B2a_sub_137_p0 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16591847 16591847) (.lf 22245453 22245453)) (.spT (.lf 16576375 16576375) (.lf 22224710 22224710))) (.spC (.spT (.lf 27899060 27899060) (.lf 29994808 30972868)) (.spT (.lf 27873044 27873044) (.lf 29980155 30928908)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_137_p1 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16561045 16561045) (.lf 22204156 22204156)) (.spT (.lf 16545855 16545855) (.lf 22183790 22183790))) (.spC (.spT (.lf 27847266 27847266) (.lf 29950892 30902099)) (.spT (.lf 27821725 27821725) (.lf 29936260 30872836)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_137_p2 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16530805 16530805) (.lf 22163612 22163612)) (.spT (.lf 16515894 16515894) (.lf 22143620 22143620))) (.spC (.spT (.lf 27796419 27796419) (.lf 29892494 30831515)) (.spT (.lf 27771346 27771346) (.lf 29877884 30802294)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_137_p3 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16501121 16501121) (.lf 22123814 22123814)) (.spT (.lf 16486486 16486486) (.lf 22104191 22104191))) (.spC (.spT (.lf 27746506 27746506) (.lf 29848728 30778268)) (.spT (.lf 27721897 27721897) (.lf 29834139 30749090)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_137_p4 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16471988 16471988) (.lf 22084752 22084752)) (.spT (.lf 16457625 16457625) (.lf 22065496 22065496))) (.spC (.spT (.lf 27697517 27697517) (.lf 29805216 30708036)) (.spT (.lf 27673366 27673366) (.lf 29790656 30678915)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_137_p5 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16443397 16443397) (.lf 22046420 22046420)) (.spT (.lf 16429304 16429304) (.lf 22027525 22027525))) (.spC (.spT (.lf 27649443 27649443) (.lf 29776138 30664162)) (.spT (.lf 27625746 27625746) (.lf 29747060 30635084)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_137_p6 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16415345 16415345) (.lf 22008809 22008809)) (.spT (.lf 16401519 16401519) (.lf 21990272 21990272))) (.spC (.spT (.lf 27602273 27602273) (.lf 29703499 30600876)) (.spT (.lf 27579024 27579024) (.lf 29703499 30571840)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_137_p7 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16387825 16387825) (.lf 21971911 21971911)) (.spT (.lf 16374262 16374262) (.lf 21953728 21953728))) (.spC (.spT (.lf 27555998 27555998) (.lf 29674506 30530793)) (.spT (.lf 27533193 27533193) (.lf 29645513 30501800)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_137 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16591847 16591847) (.lf 22245453 22245453)) (.spT (.lf 16576375 16576375) (.lf 22224710 22224710))) (.spC (.spT (.lf 27899060 27899060) (.lf 29994808 30972868)) (.spT (.lf 27873044 27873044) (.lf 29980155 30928908)))) (.spT (.spC (.spT (.lf 16561045 16561045) (.lf 22204156 22204156)) (.spT (.lf 16545855 16545855) (.lf 22183790 22183790))) (.spC (.spT (.lf 27847266 27847266) (.lf 29950892 30902099)) (.spT (.lf 27821725 27821725) (.lf 29936260 30872836))))) (.spC (.spT (.spC (.spT (.lf 16530805 16530805) (.lf 22163612 22163612)) (.spT (.lf 16515894 16515894) (.lf 22143620 22143620))) (.spC (.spT (.lf 27796419 27796419) (.lf 29892494 30831515)) (.spT (.lf 27771346 27771346) (.lf 29877884 30802294)))) (.spT (.spC (.spT (.lf 16501121 16501121) (.lf 22123814 22123814)) (.spT (.lf 16486486 16486486) (.lf 22104191 22104191))) (.spC (.spT (.lf 27746506 27746506) (.lf 29848728 30778268)) (.spT (.lf 27721897 27721897) (.lf 29834139 30749090)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16471988 16471988) (.lf 22084752 22084752)) (.spT (.lf 16457625 16457625) (.lf 22065496 22065496))) (.spC (.spT (.lf 27697517 27697517) (.lf 29805216 30708036)) (.spT (.lf 27673366 27673366) (.lf 29790656 30678915)))) (.spT (.spC (.spT (.lf 16443397 16443397) (.lf 22046420 22046420)) (.spT (.lf 16429304 16429304) (.lf 22027525 22027525))) (.spC (.spT (.lf 27649443 27649443) (.lf 29776138 30664162)) (.spT (.lf 27625746 27625746) (.lf 29747060 30635084))))) (.spC (.spT (.spC (.spT (.lf 16415345 16415345) (.lf 22008809 22008809)) (.spT (.lf 16401519 16401519) (.lf 21990272 21990272))) (.spC (.spT (.lf 27602273 27602273) (.lf 29703499 30600876)) (.spT (.lf 27579024 27579024) (.lf 29703499 30571840)))) (.spT (.spC (.spT (.lf 16387825 16387825) (.lf 21971911 21971911)) (.spT (.lf 16374262 16374262) (.lf 21953728 21953728))) (.spC (.spT (.lf 27555998 27555998) (.lf 29674506 30530793)) (.spT (.lf 27533193 27533193) (.lf 29645513 30501800))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B2a_sub_137_p0 c4_B2a_sub_137_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B2a_sub_137_p2 c4_B2a_sub_137_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B2a_sub_137_p4 c4_B2a_sub_137_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B2a_sub_137_p6 c4_B2a_sub_137_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17167002 17167002) (.lf 23016590 23016590)) (.spT (.lf 17146512 17146512) (.lf 22989119 22989119))) (.spC (.spT (.lf 28866179 28866179) (.lf 30900743 32162508)) (.spT (.lf 28831725 28831725) (.lf 30870537 32117199)))) (.spT (.spC (.spT (.lf 17126196 17126196) (.lf 22961880 22961880)) (.spT (.lf 17106052 17106052) (.lf 22934872 22934872))) (.spC (.spT (.lf 28797564 28797564) (.lf 30855493 32074301)) (.spT (.lf 28763691 28763691) (.lf 30810273 32029080))))) (.spC (.spT (.spC (.spT (.lf 17086079 17086079) (.lf 22908093 22908093)) (.spT (.lf 17066275 17066275) (.lf 22881541 22881541))) (.spC (.spT (.lf 28730107 28730107) (.lf 30780346 31998553)) (.spT (.lf 28696807 28696807) (.lf 30765309 31953443)))) (.spT (.spC (.spT (.lf 17046641 17046641) (.lf 22855216 22855216)) (.spT (.lf 17027173 17027173) (.lf 22829115 22829115))) (.spC (.spT (.lf 28663792 28663792) (.lf 30720287 31913558)) (.spT (.lf 28631058 28631058) (.lf 30675264 31868535)))))) (.spC (.spC (.spT (.spC (.spT (.lf 17007872 17007872) (.lf 22803238 22803238)) (.spT (.lf 16988737 16988737) (.lf 22777582 22777582))) (.spC (.spT (.lf 28598603 28598603) (.lf 30660344 31840927)) (.spT (.lf 28566427 28566427) (.lf 30630387 31795992)))) (.spT (.spC (.spT (.lf 16969765 16969765) (.lf 22752146 22752146)) (.spT (.lf 16950957 16950957) (.lf 22726928 22726928))) (.spC (.spT (.lf 28534526 28534526) (.lf 30600518 31753513)) (.spT (.lf 28502900 28502900) (.lf 30570621 31723615))))) (.spC (.spT (.spC (.spT (.lf 16932310 16932310) (.lf 22701928 22701928)) (.spT (.lf 16913824 16913824) (.lf 22677143 22677143))) (.spC (.spT (.lf 28471546 28471546) (.lf 30540810 31683963)) (.spT (.lf 28440462 28440462) (.lf 30510970 31639204)))) (.spT (.spC (.spT (.lf 16895499 16895499) (.lf 22652573 22652573)) (.spT (.lf 16877332 16877332) (.lf 22628216 22628216))) (.spC (.spT (.lf 28409648 28409648) (.lf 30481218 31609043)) (.spT (.lf 28379100 28379100) (.lf 30451437 31564371))))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16859322 16859322) (.lf 22604070 22604070)) (.spT (.lf 16841470 16841470) (.lf 22580135 22580135))) (.spC (.spT (.lf 28348818 28348818) (.lf 30422963 31526878)) (.spT (.lf 28318799 28318799) (.lf 30408101 31497154)))) (.spT (.spC (.spT (.lf 16823773 16823773) (.lf 22556408 22556408)) (.spT (.lf 16806232 16806232) (.lf 22532889 22532889))) (.spC (.spT (.lf 28289042 28289042) (.lf 30363601 31457732)) (.spT (.lf 28259546 28259546) (.lf 30348768 31413232))))) (.spC (.spT (.spC (.spT (.lf 16788844 16788844) (.lf 22509576 22509576)) (.spT (.lf 16771608 16771608) (.lf 22486468 22486468))) (.spC (.spT (.lf 28230308 28230308) (.lf 30304391 31383312)) (.spT (.lf 28201327 28201327) (.lf 30274783 31338899)))) (.spT (.spC (.spT (.lf 16754525 16754525) (.lf 22463564 22463564)) (.spT (.lf 16737593 16737593) (.lf 22440862 22440862))) (.spC (.spT (.lf 28172602 28172602) (.lf 30260022 31311791)) (.spT (.lf 28144130 28144130) (.lf 30230456 31267444)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16720811 16720811) (.lf 22418361 22418361)) (.spT (.lf 16704178 16704178) (.lf 22396060 22396060))) (.spC (.spT (.lf 28115911 28115911) (.lf 30201078 31243168)) (.spT (.lf 28087943 28087943) (.lf 30171570 31198907)))) (.spT (.spC (.spT (.lf 16687693 16687693) (.lf 22373958 22373958)) (.spT (.lf 16671355 16671355) (.lf 22352054 22352054))) (.spC (.spT (.lf 28060224 28060224) (.lf 30142149 31171919)) (.spT (.lf 28032752 28032752) (.lf 30112684 31127723))))) (.spC (.spT (.spC (.spT (.lf 16655164 16655164) (.lf 22330346 22330346)) (.spT (.lf 16639119 16639119) (.lf 22308833 22308833))) (.spC (.spT (.lf 28005527 28005527) (.lf 30098002 31097933)) (.spT (.lf 27978547 27978547) (.lf 30083299 31068526)))) (.spT (.spC (.spT (.lf 16623218 16623218) (.lf 22287514 22287514)) (.spT (.lf 16607461 16607461) (.lf 22266388 22266388))) (.spC (.spT (.lf 27951810 27951810) (.lf 30039275 31029676)) (.spT (.lf 27925314 27925314) (.lf 30024593 31000312))))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16591847 16591847) (.lf 22245453 22245453)) (.spT (.lf 16576375 16576375) (.lf 22224710 22224710))) (.spC (.spT (.lf 27899060 27899060) (.lf 29994808 30972868)) (.spT (.lf 27873044 27873044) (.lf 29980155 30928908)))) (.spT (.spC (.spT (.lf 16561045 16561045) (.lf 22204156 22204156)) (.spT (.lf 16545855 16545855) (.lf 22183790 22183790))) (.spC (.spT (.lf 27847266 27847266) (.lf 29950892 30902099)) (.spT (.lf 27821725 27821725) (.lf 29936260 30872836))))) (.spC (.spT (.spC (.spT (.lf 16530805 16530805) (.lf 22163612 22163612)) (.spT (.lf 16515894 16515894) (.lf 22143620 22143620))) (.spC (.spT (.lf 27796419 27796419) (.lf 29892494 30831515)) (.spT (.lf 27771346 27771346) (.lf 29877884 30802294)))) (.spT (.spC (.spT (.lf 16501121 16501121) (.lf 22123814 22123814)) (.spT (.lf 16486486 16486486) (.lf 22104191 22104191))) (.spC (.spT (.lf 27746506 27746506) (.lf 29848728 30778268)) (.spT (.lf 27721897 27721897) (.lf 29834139 30749090)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16471988 16471988) (.lf 22084752 22084752)) (.spT (.lf 16457625 16457625) (.lf 22065496 22065496))) (.spC (.spT (.lf 27697517 27697517) (.lf 29805216 30708036)) (.spT (.lf 27673366 27673366) (.lf 29790656 30678915)))) (.spT (.spC (.spT (.lf 16443397 16443397) (.lf 22046420 22046420)) (.spT (.lf 16429304 16429304) (.lf 22027525 22027525))) (.spC (.spT (.lf 27649443 27649443) (.lf 29776138 30664162)) (.spT (.lf 27625746 27625746) (.lf 29747060 30635084))))) (.spC (.spT (.spC (.spT (.lf 16415345 16415345) (.lf 22008809 22008809)) (.spT (.lf 16401519 16401519) (.lf 21990272 21990272))) (.spC (.spT (.lf 27602273 27602273) (.lf 29703499 30600876)) (.spT (.lf 27579024 27579024) (.lf 29703499 30571840)))) (.spT (.spC (.spT (.lf 16387825 16387825) (.lf 21971911 21971911)) (.spT (.lf 16374262 16374262) (.lf 21953728 21953728))) (.spC (.spT (.lf 27555998 27555998) (.lf 29674506 30530793)) (.spT (.lf 27533193 27533193) (.lf 29645513 30501800))))))) = true) :=
  ⟨c4_B2a_sub_135, c4_B2a_sub_136, c4_B2a_sub_137⟩

-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P05_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:11:40.674474+00:00
-- url     : https://prove2.me/submissions/9462f7ee-96d5-450b-9609-0e2801d0d089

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

private theorem c4_B0a_sub_81_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212473105161143210062666268672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8795750 8795750) (.lf 9461377 9504507)) (.spT (.lf 8789451 8789451) (.lf 9452138 9495267))) (.lf 12222163 12222163)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212473105161143210062666268672, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8783164 8783164) (.lf 9447531 9490676)) (.spT (.lf 8776889 8776889) (.lf 9442918 9486063))) (.lf 12211062 12211062)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14965815 14965815) (.lf 16297250 16382712)) (.spT (.lf 14955892 14955892) (.lf 16289301 16374762))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212492447974257044129461567488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8770627 8770627) (.lf 9436996 9480170)) (.spT (.lf 8764377 8764377) (.lf 9427789 9470963))) (.lf 12200009 12200009)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212492447974257044129461567488, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8758139 8758139) (.lf 9423181 9466366)) (.spT (.lf 8751913 8751913) (.lf 9418582 9461767))) (.lf 12189004 12189004)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14946016 14946016) (.lf 16273436 16358870)) (.spT (.lf 14936187 14936187) (.lf 16265497 16350932))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21821449 21821449) (.lf 27309931 27309931)) (.spT (.lf 21807583 21807583) (.lf 27300774 27300774))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212511790787370878196256866304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8745700 8745700) (.lf 9411643 9456937)) (.spT (.lf 8739498 8739498) (.lf 9402452 9447745))) (.lf 12178046 12178046)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212511790787370878196256866304, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8733309 8733309) (.lf 9397870 9443172)) (.spT (.lf 8727131 8727131) (.lf 9393281 9438583))) (.lf 12167135 12167135)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14926404 14926404) (.lf 16260148 16345607)) (.spT (.lf 14916668 14916668) (.lf 16252209 16337668))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212531133600484712263052165120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8720965 8720965) (.lf 9384123 9429352)) (.spT (.lf 8714812 8714812) (.lf 9379539 9424767))) (.lf 12156271 12156271)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212531133600484712263052165120, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8708670 8708670) (.lf 9373622 9418851)) (.spT (.lf 8702540 8702540) (.lf 9369047 9414276))) (.lf 12145453 12145453)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14906978 14906978) (.lf 16236365 16321796)) (.spT (.lf 14897333 14897333) (.lf 16228437 16313869))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_81_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21793896 21793896) (.lf 27291788 27291788)) (.spT (.lf 21780383 21780383) (.lf 27282970 27282970))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_81 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8795750 8795750) (.lf 9461377 9504507)) (.spT (.lf 8789451 8789451) (.lf 9452138 9495267))) (.lf 12222163 12222163)) (.spT (.spC (.spT (.lf 8783164 8783164) (.lf 9447531 9490676)) (.spT (.lf 8776889 8776889) (.lf 9442918 9486063))) (.lf 12211062 12211062))) (.spC (.spT (.lf 14965815 14965815) (.lf 16297250 16382712)) (.spT (.lf 14955892 14955892) (.lf 16289301 16374762)))) (.spT (.spC (.spT (.spC (.spT (.lf 8770627 8770627) (.lf 9436996 9480170)) (.spT (.lf 8764377 8764377) (.lf 9427789 9470963))) (.lf 12200009 12200009)) (.spT (.spC (.spT (.lf 8758139 8758139) (.lf 9423181 9466366)) (.spT (.lf 8751913 8751913) (.lf 9418582 9461767))) (.lf 12189004 12189004))) (.spC (.spT (.lf 14946016 14946016) (.lf 16273436 16358870)) (.spT (.lf 14936187 14936187) (.lf 16265497 16350932))))) (.spC (.spT (.lf 21821449 21821449) (.lf 27309931 27309931)) (.spT (.lf 21807583 21807583) (.lf 27300774 27300774)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8745700 8745700) (.lf 9411643 9456937)) (.spT (.lf 8739498 8739498) (.lf 9402452 9447745))) (.lf 12178046 12178046)) (.spT (.spC (.spT (.lf 8733309 8733309) (.lf 9397870 9443172)) (.spT (.lf 8727131 8727131) (.lf 9393281 9438583))) (.lf 12167135 12167135))) (.spC (.spT (.lf 14926404 14926404) (.lf 16260148 16345607)) (.spT (.lf 14916668 14916668) (.lf 16252209 16337668)))) (.spT (.spC (.spT (.spC (.spT (.lf 8720965 8720965) (.lf 9384123 9429352)) (.spT (.lf 8714812 8714812) (.lf 9379539 9424767))) (.lf 12156271 12156271)) (.spT (.spC (.spT (.lf 8708670 8708670) (.lf 9373622 9418851)) (.spT (.lf 8702540 8702540) (.lf 9369047 9414276))) (.lf 12145453 12145453))) (.spC (.spT (.lf 14906978 14906978) (.lf 16236365 16321796)) (.spT (.lf 14897333 14897333) (.lf 16228437 16313869))))) (.spC (.spT (.lf 21793896 21793896) (.lf 27291788 27291788)) (.spT (.lf 21780383 21780383) (.lf 27282970 27282970))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212473105161143210062666268672, 0, true⟩) (by decide +kernel) c4_B0a_sub_81_p0 c4_B0a_sub_81_p1) c4_B0a_sub_81_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212492447974257044129461567488, 0, true⟩) (by decide +kernel) c4_B0a_sub_81_p3 c4_B0a_sub_81_p4) c4_B0a_sub_81_p5)) c4_B0a_sub_81_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212511790787370878196256866304, 0, true⟩) (by decide +kernel) c4_B0a_sub_81_p7 c4_B0a_sub_81_p8) c4_B0a_sub_81_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212531133600484712263052165120, 0, true⟩) (by decide +kernel) c4_B0a_sub_81_p10 c4_B0a_sub_81_p11) c4_B0a_sub_81_p12)) c4_B0a_sub_81_p13))

private theorem c4_B0a_sub_82_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212550476413598546329847463936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8696421 8696421) (.lf 9359898 9405204)) (.spT (.lf 8690315 8690315) (.lf 9355328 9400634))) (.lf 12134682 12134682)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212550476413598546329847463936, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8684220 8684220) (.lf 9350753 9396065)) (.spT (.lf 8678137 8678137) (.lf 9346187 9391499))) (.lf 12123956 12123956)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14887733 14887733) (.lf 16220501 16305954)) (.spT (.lf 14878179 14878179) (.lf 16212585 16298038))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212569819226712380396642762752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8672066 8672066) (.lf 9341612 9383752)) (.spT (.lf 8666006 8666006) (.lf 9332494 9374633))) (.lf 12113276 12113276)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212569819226712380396642762752, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8659958 8659958) (.lf 9327926 9370076)) (.spT (.lf 8653922 8653922) (.lf 9323371 9365521))) (.lf 12102642 12102642)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14868670 14868670) (.lf 16204622 16288718)) (.spT (.lf 14859205 14859205) (.lf 16196721 16280817))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21767044 21767044) (.lf 27274320 27274320)) (.spT (.lf 21753877 21753877) (.lf 27265834 27265834))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212589162039826214463438061568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8647897 8647897) (.lf 9317152 9359586)) (.spT (.lf 8641883 8641883) (.lf 9308062 9350497))) (.lf 12092053 12092053)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212589162039826214463438061568, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8635881 8635881) (.lf 9303544 9345988)) (.spT (.lf 8629891 8629891) (.lf 9299003 9341448))) (.lf 12081509 12081509)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14849784 14849784) (.lf 16185954 16267537)) (.spT (.lf 14840408 14840408) (.lf 16178039 16259623))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212608504852940048530233360384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8623912 8623912) (.lf 9294383 9336878)) (.spT (.lf 8617944 8617944) (.lf 9285311 9327806))) (.lf 12071009 12071009)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212608504852940048530233360384, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8611988 8611988) (.lf 9280806 9323311)) (.spT (.lf 8606042 8606042) (.lf 9276274 9318780))) (.lf 12060554 12060554)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p12 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14831075 14831075) (.lf 16170078 16251646)) (.spT (.lf 14821786 14821786) (.lf 16162178 16243746))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_82_p13 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21740879 21740879) (.lf 27257510 27257510)) (.spT (.lf 21728049 21728049) (.lf 27249348 27249348))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_82 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8696421 8696421) (.lf 9359898 9405204)) (.spT (.lf 8690315 8690315) (.lf 9355328 9400634))) (.lf 12134682 12134682)) (.spT (.spC (.spT (.lf 8684220 8684220) (.lf 9350753 9396065)) (.spT (.lf 8678137 8678137) (.lf 9346187 9391499))) (.lf 12123956 12123956))) (.spC (.spT (.lf 14887733 14887733) (.lf 16220501 16305954)) (.spT (.lf 14878179 14878179) (.lf 16212585 16298038)))) (.spT (.spC (.spT (.spC (.spT (.lf 8672066 8672066) (.lf 9341612 9383752)) (.spT (.lf 8666006 8666006) (.lf 9332494 9374633))) (.lf 12113276 12113276)) (.spT (.spC (.spT (.lf 8659958 8659958) (.lf 9327926 9370076)) (.spT (.lf 8653922 8653922) (.lf 9323371 9365521))) (.lf 12102642 12102642))) (.spC (.spT (.lf 14868670 14868670) (.lf 16204622 16288718)) (.spT (.lf 14859205 14859205) (.lf 16196721 16280817))))) (.spC (.spT (.lf 21767044 21767044) (.lf 27274320 27274320)) (.spT (.lf 21753877 21753877) (.lf 27265834 27265834)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8647897 8647897) (.lf 9317152 9359586)) (.spT (.lf 8641883 8641883) (.lf 9308062 9350497))) (.lf 12092053 12092053)) (.spT (.spC (.spT (.lf 8635881 8635881) (.lf 9303544 9345988)) (.spT (.lf 8629891 8629891) (.lf 9299003 9341448))) (.lf 12081509 12081509))) (.spC (.spT (.lf 14849784 14849784) (.lf 16185954 16267537)) (.spT (.lf 14840408 14840408) (.lf 16178039 16259623)))) (.spT (.spC (.spT (.spC (.spT (.lf 8623912 8623912) (.lf 9294383 9336878)) (.spT (.lf 8617944 8617944) (.lf 9285311 9327806))) (.lf 12071009 12071009)) (.spT (.spC (.spT (.lf 8611988 8611988) (.lf 9280806 9323311)) (.spT (.lf 8606042 8606042) (.lf 9276274 9318780))) (.lf 12060554 12060554))) (.spC (.spT (.lf 14831075 14831075) (.lf 16170078 16251646)) (.spT (.lf 14821786 14821786) (.lf 16162178 16243746))))) (.spC (.spT (.lf 21740879 21740879) (.lf 27257510 27257510)) (.spT (.lf 21728049 21728049) (.lf 27249348 27249348))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212550476413598546329847463936, 0, true⟩) (by decide +kernel) c4_B0a_sub_82_p0 c4_B0a_sub_82_p1) c4_B0a_sub_82_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212569819226712380396642762752, 0, true⟩) (by decide +kernel) c4_B0a_sub_82_p3 c4_B0a_sub_82_p4) c4_B0a_sub_82_p5)) c4_B0a_sub_82_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212589162039826214463438061568, 0, true⟩) (by decide +kernel) c4_B0a_sub_82_p7 c4_B0a_sub_82_p8) c4_B0a_sub_82_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212608504852940048530233360384, 0, true⟩) (by decide +kernel) c4_B0a_sub_82_p10 c4_B0a_sub_82_p11) c4_B0a_sub_82_p12)) c4_B0a_sub_82_p13))

private theorem c4_B0a_sub_83_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38098949 38098949) (.lf 47804884 47804884)) (.spT (.lf 37983151 37983151) (.lf 47713825 47713825))) (.spC (.spT (.lf 37872055 37872055) (.lf 47627296 47627296)) (.spT (.lf 37765449 37765449) (.lf 47545088 47545088)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_83_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37663131 37663131) (.lf 47467005 47467005)) (.spT (.lf 37564914 37564914) (.lf 47392862 47392862))) (.spC (.spT (.lf 37470619 37470619) (.lf 47322486 47322486)) (.spT (.lf 37380079 37380079) (.lf 47255711 47255711)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_83_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 37293134 37293134) (.lf 47192382 47192382)) (.spT (.spC (.lf 37076391 37356987) (.lf 37076391 37356987)) (.lf 47132354 47132354))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_83_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 37004100 37284836) (.lf 37004100 37284836)) (.lf 47075487 47075487)) (.spT (.spC (.lf 36949921 37230777) (.lf 36949921 37230777)) (.lf 47021651 47021651))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_83_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 36814167 37095202) (.lf 36814167 37095202)) (.lf 46970721 46970721)) (.spT (.spC (.lf 36778233 37038951) (.lf 36778233 37038951)) (.lf 46922580 46922580))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_83_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 36724437 36985275) (.lf 36724437 36985275)) (.lf 46877117 46877117)) (.spT (.spC (.lf 36670694 36931651) (.lf 36670694 36931651)) (.lf 46834226 46834226))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_83 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 38098949 38098949) (.lf 47804884 47804884)) (.spT (.lf 37983151 37983151) (.lf 47713825 47713825))) (.spC (.spT (.lf 37872055 37872055) (.lf 47627296 47627296)) (.spT (.lf 37765449 37765449) (.lf 47545088 47545088)))) (.spC (.spC (.spT (.lf 37663131 37663131) (.lf 47467005 47467005)) (.spT (.lf 37564914 37564914) (.lf 47392862 47392862))) (.spC (.spT (.lf 37470619 37470619) (.lf 47322486 47322486)) (.spT (.lf 37380079 37380079) (.lf 47255711 47255711))))) (.spC (.spC (.spC (.spT (.lf 37293134 37293134) (.lf 47192382 47192382)) (.spT (.spC (.lf 37076391 37356987) (.lf 37076391 37356987)) (.lf 47132354 47132354))) (.spC (.spT (.spC (.lf 37004100 37284836) (.lf 37004100 37284836)) (.lf 47075487 47075487)) (.spT (.spC (.lf 36949921 37230777) (.lf 36949921 37230777)) (.lf 47021651 47021651)))) (.spC (.spC (.spT (.spC (.lf 36814167 37095202) (.lf 36814167 37095202)) (.lf 46970721 46970721)) (.spT (.spC (.lf 36778233 37038951) (.lf 36778233 37038951)) (.lf 46922580 46922580))) (.spC (.spT (.spC (.lf 36724437 36985275) (.lf 36724437 36985275)) (.lf 46877117 46877117)) (.spT (.spC (.lf 36670694 36931651) (.lf 36670694 36931651)) (.lf 46834226 46834226)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B0a_sub_83_p0 c4_B0a_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) c4_B0a_sub_83_p2 c4_B0a_sub_83_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) c4_B0a_sub_83_p4 c4_B0a_sub_83_p5)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8795750 8795750) (.lf 9461377 9504507)) (.spT (.lf 8789451 8789451) (.lf 9452138 9495267))) (.lf 12222163 12222163)) (.spT (.spC (.spT (.lf 8783164 8783164) (.lf 9447531 9490676)) (.spT (.lf 8776889 8776889) (.lf 9442918 9486063))) (.lf 12211062 12211062))) (.spC (.spT (.lf 14965815 14965815) (.lf 16297250 16382712)) (.spT (.lf 14955892 14955892) (.lf 16289301 16374762)))) (.spT (.spC (.spT (.spC (.spT (.lf 8770627 8770627) (.lf 9436996 9480170)) (.spT (.lf 8764377 8764377) (.lf 9427789 9470963))) (.lf 12200009 12200009)) (.spT (.spC (.spT (.lf 8758139 8758139) (.lf 9423181 9466366)) (.spT (.lf 8751913 8751913) (.lf 9418582 9461767))) (.lf 12189004 12189004))) (.spC (.spT (.lf 14946016 14946016) (.lf 16273436 16358870)) (.spT (.lf 14936187 14936187) (.lf 16265497 16350932))))) (.spC (.spT (.lf 21821449 21821449) (.lf 27309931 27309931)) (.spT (.lf 21807583 21807583) (.lf 27300774 27300774)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8745700 8745700) (.lf 9411643 9456937)) (.spT (.lf 8739498 8739498) (.lf 9402452 9447745))) (.lf 12178046 12178046)) (.spT (.spC (.spT (.lf 8733309 8733309) (.lf 9397870 9443172)) (.spT (.lf 8727131 8727131) (.lf 9393281 9438583))) (.lf 12167135 12167135))) (.spC (.spT (.lf 14926404 14926404) (.lf 16260148 16345607)) (.spT (.lf 14916668 14916668) (.lf 16252209 16337668)))) (.spT (.spC (.spT (.spC (.spT (.lf 8720965 8720965) (.lf 9384123 9429352)) (.spT (.lf 8714812 8714812) (.lf 9379539 9424767))) (.lf 12156271 12156271)) (.spT (.spC (.spT (.lf 8708670 8708670) (.lf 9373622 9418851)) (.spT (.lf 8702540 8702540) (.lf 9369047 9414276))) (.lf 12145453 12145453))) (.spC (.spT (.lf 14906978 14906978) (.lf 16236365 16321796)) (.spT (.lf 14897333 14897333) (.lf 16228437 16313869))))) (.spC (.spT (.lf 21793896 21793896) (.lf 27291788 27291788)) (.spT (.lf 21780383 21780383) (.lf 27282970 27282970))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8696421 8696421) (.lf 9359898 9405204)) (.spT (.lf 8690315 8690315) (.lf 9355328 9400634))) (.lf 12134682 12134682)) (.spT (.spC (.spT (.lf 8684220 8684220) (.lf 9350753 9396065)) (.spT (.lf 8678137 8678137) (.lf 9346187 9391499))) (.lf 12123956 12123956))) (.spC (.spT (.lf 14887733 14887733) (.lf 16220501 16305954)) (.spT (.lf 14878179 14878179) (.lf 16212585 16298038)))) (.spT (.spC (.spT (.spC (.spT (.lf 8672066 8672066) (.lf 9341612 9383752)) (.spT (.lf 8666006 8666006) (.lf 9332494 9374633))) (.lf 12113276 12113276)) (.spT (.spC (.spT (.lf 8659958 8659958) (.lf 9327926 9370076)) (.spT (.lf 8653922 8653922) (.lf 9323371 9365521))) (.lf 12102642 12102642))) (.spC (.spT (.lf 14868670 14868670) (.lf 16204622 16288718)) (.spT (.lf 14859205 14859205) (.lf 16196721 16280817))))) (.spC (.spT (.lf 21767044 21767044) (.lf 27274320 27274320)) (.spT (.lf 21753877 21753877) (.lf 27265834 27265834)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8647897 8647897) (.lf 9317152 9359586)) (.spT (.lf 8641883 8641883) (.lf 9308062 9350497))) (.lf 12092053 12092053)) (.spT (.spC (.spT (.lf 8635881 8635881) (.lf 9303544 9345988)) (.spT (.lf 8629891 8629891) (.lf 9299003 9341448))) (.lf 12081509 12081509))) (.spC (.spT (.lf 14849784 14849784) (.lf 16185954 16267537)) (.spT (.lf 14840408 14840408) (.lf 16178039 16259623)))) (.spT (.spC (.spT (.spC (.spT (.lf 8623912 8623912) (.lf 9294383 9336878)) (.spT (.lf 8617944 8617944) (.lf 9285311 9327806))) (.lf 12071009 12071009)) (.spT (.spC (.spT (.lf 8611988 8611988) (.lf 9280806 9323311)) (.spT (.lf 8606042 8606042) (.lf 9276274 9318780))) (.lf 12060554 12060554))) (.spC (.spT (.lf 14831075 14831075) (.lf 16170078 16251646)) (.spT (.lf 14821786 14821786) (.lf 16162178 16243746))))) (.spC (.spT (.lf 21740879 21740879) (.lf 27257510 27257510)) (.spT (.lf 21728049 21728049) (.lf 27249348 27249348))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 38098949 38098949) (.lf 47804884 47804884)) (.spT (.lf 37983151 37983151) (.lf 47713825 47713825))) (.spC (.spT (.lf 37872055 37872055) (.lf 47627296 47627296)) (.spT (.lf 37765449 37765449) (.lf 47545088 47545088)))) (.spC (.spC (.spT (.lf 37663131 37663131) (.lf 47467005 47467005)) (.spT (.lf 37564914 37564914) (.lf 47392862 47392862))) (.spC (.spT (.lf 37470619 37470619) (.lf 47322486 47322486)) (.spT (.lf 37380079 37380079) (.lf 47255711 47255711))))) (.spC (.spC (.spC (.spT (.lf 37293134 37293134) (.lf 47192382 47192382)) (.spT (.spC (.lf 37076391 37356987) (.lf 37076391 37356987)) (.lf 47132354 47132354))) (.spC (.spT (.spC (.lf 37004100 37284836) (.lf 37004100 37284836)) (.lf 47075487 47075487)) (.spT (.spC (.lf 36949921 37230777) (.lf 36949921 37230777)) (.lf 47021651 47021651)))) (.spC (.spC (.spT (.spC (.lf 36814167 37095202) (.lf 36814167 37095202)) (.lf 46970721 46970721)) (.spT (.spC (.lf 36778233 37038951) (.lf 36778233 37038951)) (.lf 46922580 46922580))) (.spC (.spT (.spC (.lf 36724437 36985275) (.lf 36724437 36985275)) (.lf 46877117 46877117)) (.spT (.spC (.lf 36670694 36931651) (.lf 36670694 36931651)) (.lf 46834226 46834226)))))) = true) :=
  ⟨c4_B0a_sub_81, c4_B0a_sub_82, c4_B0a_sub_83⟩

-- Prove2me | solution 2 for SymQStab.Half.Certificate.C4_B12_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:44.957155+00:00
-- url     : https://prove2.me/submissions/1e05def8-14c9-4249-bc85-3a82403cee3b

import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 500000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data
theorem solution :
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 12333481 24059866) (.lf 16109036 31359273)) (.spT (.lf 12297383 23924068) (.lf 16061888 31202111))) (.spC (.spT (.spC (.lf 12249440 23780238) (.lf 12249440 23780238)) (.lf 15999268 31029907)) (.spT (.spC (.lf 12213623 23645498) (.lf 12142058 23466587)) (.lf 15952487 30873968)))) (.spC (.spC (.spT (.spC (.lf 12106865 23377498) (.lf 12083080 23306141)) (.lf 15906249 30703945)) (.spT (.spC (.lf 12018709 23122412) (.spT (.lf 10145737 19482147) (.lf 12024577 23145886))) (.lf 15859740 30556665))) (.spC (.spT (.spC (.spT (.lf 10130873 19408963) (.lf 12006960 23067334)) (.spT (.lf 10096313 19345376) (.lf 11966001 22991267))) (.lf 15813351 30409626)) (.spT (.spC (.spT (.lf 9978401 19180837) (.lf 11936779 22911081)) (.spT (.lf 9958893 19118120) (.lf 11913442 22841070))) (.lf 15767023 30255199))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9939872 19045943) (.lf 11890688 22761783)) (.spT (.lf 9910694 18987042) (.lf 11855783 22691975))) (.lf 15721510 30119606)) (.spT (.spC (.spT (.lf 9895059 18919736) (.lf 11837079 22618824)) (.spT (.lf 9866238 18850064) (.lf 11802603 22538378))) (.lf 15690834 29981564))) (.spC (.spT (.spC (.spT (.lf 9846977 18787321) (.lf 11779562 22468434)) (.spT (.lf 9823031 18727521) (.lf 11750915 22399682))) (.lf 15644969 29844029)) (.spT (.spC (.spT (.lf 9799084 18663201) (.lf 11722268 22326410)) (.spT (.lf 9779963 18601730) (.lf 11699396 22257791))) (.lf 15614443 29721922)))) (.spC (.spC (.spT (.spC (.spT (.lf 9760777 18455319) (.lf 11676444 22195430)) (.spT (.lf 9650669 18394208) (.lf 11653639 22127014))) (.lf 15568592 29599634)) (.spT (.spC (.spT (.lf 9631857 18325006) (.lf 11630922 22050536)) (.spT (.lf 9613008 18275394) (.lf 11608161 21993633))) (.lf 15538244 29463067))) (.spC (.spT (.spC (.spT (.lf 9594279 18217350) (.lf 11585544 21928344)) (.spT (.lf 9575485 18156535) (.lf 11562849 21860261))) (.lf 15492781 29341882)) (.spT (.spC (.spT (.lf 9556801 18102742) (.lf 11540288 21799240)) (.spT (.lf 9533354 18043860) (.lf 11511975 21731289))) (.lf 15462551 29220963)))))) = true) := by
  first | rfl | decide

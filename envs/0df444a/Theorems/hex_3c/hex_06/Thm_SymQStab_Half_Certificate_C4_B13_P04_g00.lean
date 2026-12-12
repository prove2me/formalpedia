-- Prove2me | Theorems.hex_3c.hex_06.Thm_SymQStab_Half_Certificate_C4_B13_P04_g00
-- name    : SymQStab.Half.Certificate.C4_B13_P04_g00
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T21:57:32.485142+00:00
-- url     : https://prove2.me/theorems/3c06374a-6001-5cb9-aa90-7212156bfe9b
-- title:
--   Exact Check 4 witness trees for B13 P04, group 1
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B13_P04.lean#L16-L69

import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

theorem SymQStab.Half.Certificate.C4_B13_P04_g00 :
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 378104153 428795158) (.lf 417668450 474477645)) (.spT (.lf 377771305 420704620) (.lf 416851095 464669384))) (.lf 573480547 647817468)) (.spT (.spC (.spT (.lf 377496961 412799983) (.lf 416548371 456732819)) (.spT (.lf 376683390 405899695) (.lf 416548371 449018960))) (.lf 572362652 623956435))) (.spC (.spT (.spC (.spT (.lf 377677572 400454813) (.lf 417647768 442872165)) (.spT (.lf 379161570 395363385) (.lf 419288820 437128482))) (.lf 575705401 604606970)) (.spT (.spC (.spT (.lf 381013658 390929420) (.lf 421336918 432075603)) (.spT (.lf 383631024 387340536) (.lf 424231283 427940795))) (.lf 582180942 591571987)))) = true) ∧
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 727668995 822732562) (.lf 802945097 908986430)) (.spT (.lf 727668995 792999969) (.lf 802945097 876117333))) (.spC (.lf 1094477181 1224112381) (.lf 1094477181 1224112381))) (.spT (.spC (.spT (.lf 730489223 769117693) (.lf 806057074 849408534)) (.spT (.lf 739100098 752353705) (.lf 815558729 830405224))) (.lf 1111107124 1151467322))) = true) ∧
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1374751427 1540075977) (.lf 1642636609 1843286677)) (.spT (.lf 1396316155 1449164716) (.lf 1665413487 1733211900))) (.spC (.spT (.lf 1889652936 2129897063) (.spC (.lf 2125368479 2404898530) (.lf 2125368479 2404898530))) (.spT (.lf 1923065267 2001079368) (.spC (.spT (.lf 2154363813 2290509428) (.lf 2210986917 2351326836)) (.spT (.lf 2187918245 2231789172) (.lf 2244541349 2290509428)))))) = true) := by sorry

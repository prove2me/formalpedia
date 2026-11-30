-- Prove2me | solution 1 for PaddedDescent.F.certMark
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:54:32.389509+00:00
-- url     : https://prove2.me/submissions/fcffdcfa-5538-4bf6-b21e-175e31866e4f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_1a.hex_22.Def_ToTuring_Poly_Digits
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Theorems.hex_00.hex_74.Thm_PaddedDescent_F_Mark_Cert_markF_keeps

set_option autoImplicit false
section
section
open PaddedDescent PaddedDescent.F
open Groundwork Groundwork.Prog
namespace PaddedDescent.F
theorem _root_.solution : StCertMark := Mark.Cert.markF_keeps
end PaddedDescent.F

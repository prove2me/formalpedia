-- Prove2me | solution 1 for RecursionToBound.thresholds_polyT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:41:58.572716+00:00
-- url     : https://prove2.me/submissions/73a51421-a228-4284-bb94-4e12f5f8390b

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_d7.hex_a1.Def_RecursionToBound_Cert_Numbers
import Definitions.hex_98.hex_9d.Def_CountKSatRate_Cert
import Definitions.hex_30.hex_c5.Def_StepSparsify_CertThCal
import Definitions.hex_8a.hex_8d.Def_UniformInK_Cert_Sparsify
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_07.hex_30.Def_ClauseBound_ParityChecks_CertLib
import Definitions.hex_4d.hex_c8.Def_RecursionToBound_Cert_Thresholds
import Theorems.hex_84.hex_55.Thm_RecursionToBound_alphaC_polyT
import Theorems.hex_12.hex_ef.Thm_StepSparsify_CertThCal_thetaC_polyT


set_option autoImplicit false
section
section
open RecursionToBound
open Groundwork Groundwork.Sparsify WidthK.Prog CountKSat CountKSat.Poly PaddedDescent PaddedDescent.F CountKSatRate CountKSatRate.Cert UniformInK UniformInK.CertSparsify SparsificationLemma
variable {α : Type} [Enc α]
namespace RecursionToBound
theorem _root_.solution {k i : α → ℕ} {r : α → ℕ × ℕ} (hk : PolyT k) (hr : PolyT r) (hi : Unary i) : PolyT fun x => thresholds (k x) (r x) (i x) :=
  _root_.StepSparsify.CertThCal.thetaC_polyT (alphaC_polyT hk hr) hi
end RecursionToBound

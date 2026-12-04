-- Prove2me | Theorems.hex_2e.hex_38.Thm_P2M_Formalism_IndefR_Cx_EigenprojectionMatrices_toLin__sub_pow_31b870d3965b
-- name    : P2M_Formalism_IndefR_Cx_EigenprojectionMatrices_toLin__sub_pow_31b870d3965b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:16:24.171795+00:00
-- url     : https://prove2.me/theorems/2e38e3d4-085b-5291-900d-37241a861df7
-- title:
--   P2 M Formalism Indef R Cx Eigenprojection Matrices to Lin  sub pow 31b870d3965b: P2 M Formalism Indef R Cx Eigenprojection Matrices to Lin  sub pow 31b870d3965b
-- statement:
--   The P2 M Formalism Indef R Cx Eigenprojection Matrices to Lin  sub pow 31b870d3965b construction uses the P2 M Formalism Indef R Cx Eigenprojection Matrices to Lin  sub pow 31b870d3965b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L386-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L386-L390

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
open Formalism.IndefR.Cx.EigenprojectionMatrices
variable {K : Type} [Field K] {I : Type} {N' : ℕ}

theorem P2M_Formalism_IndefR_Cx_EigenprojectionMatrices_toLin__sub_pow_31b870d3965b (M : Matrix (Fin N') (Fin N') K) (c : K) (m : ℕ) (u : Fin N' → K) :
    ((Matrix.toLin' M - c • (1 : Module.End K (Fin N' → K))) ^ m) u = ((M - c • 1) ^ m) *ᵥ u := by sorry

alias «Formalism».«IndefR».«Cx».«EigenprojectionMatrices».«toLin'_sub_pow» := P2M_Formalism_IndefR_Cx_EigenprojectionMatrices_toLin__sub_pow_31b870d3965b

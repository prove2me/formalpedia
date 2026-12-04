-- Prove2me | Theorems.hex_40.hex_8c.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_adj_transfer
-- name    : Formalism.IndefR.Cx.EigenprojectionMatrices.adj_transfer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:11:43.384472+00:00
-- url     : https://prove2.me/theorems/408ce655-d05f-50a1-9143-6189dd8d30a1
-- title:
--   Eigenprojection Matrices: adj transfer
-- statement:
--   The Eigenprojection Matrices construction uses the adj transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L465-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L465-L477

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

theorem Formalism.IndefR.Cx.EigenprojectionMatrices.adj_transfer {R : Type} [CommRing R] [StarRing R] {n m : ℕ} (E : Matrix (Fin m) (Fin n) R)
    (H : Matrix (Fin m) (Fin m) R) (c : R) (T T' : Matrix (Fin n) (Fin n) R) (O O' : Matrix (Fin m) (Fin m) R)
    (hT : E * T = O * E) (hT' : E * T' = O' * E) (hO : H * O = O'ᴴ * H) :
    (c • (Eᴴ * H * E)) * T = T'ᴴ * (c • (Eᴴ * H * E)) := by sorry

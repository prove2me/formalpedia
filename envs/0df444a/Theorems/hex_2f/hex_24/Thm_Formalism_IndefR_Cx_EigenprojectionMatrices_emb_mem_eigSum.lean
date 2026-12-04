-- Prove2me | Theorems.hex_2f.hex_24.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_emb_mem_eigSum
-- name    : Formalism.IndefR.Cx.EigenprojectionMatrices.emb_mem_eigSum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:09:21.598656+00:00
-- url     : https://prove2.me/theorems/2f2496eb-d836-576e-855e-cf0c24402eea
-- title:
--   Eigenprojection Matrices: emb mem eig Sum
-- statement:
--   The Eigenprojection Matrices construction uses the emb mem eig Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L392-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L392-L433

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

theorem Formalism.IndefR.Cx.EigenprojectionMatrices.emb_mem_eigSum (σ : K →+* ℂ) (M : I → Matrix (Fin N') (Fin N') K) (C : (I → K) → Prop) {u : Fin N' → K}
    (hu : u ∈ Col.eigSum (fun i => Matrix.toLin' (M i)) C) :
    (fun a => σ (u a)) ∈ Col.eigSum (linF fun i => (M i).map σ) (fun y => ∃ x, C x ∧ y = fun i => σ (x i)) := by sorry

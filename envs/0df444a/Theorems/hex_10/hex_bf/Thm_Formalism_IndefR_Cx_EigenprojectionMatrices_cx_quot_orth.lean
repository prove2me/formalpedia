-- Prove2me | Theorems.hex_10.hex_bf.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_cx_quot_orth
-- name    : Formalism.IndefR.Cx.EigenprojectionMatrices.cx_quot_orth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:11:58.813387+00:00
-- url     : https://prove2.me/theorems/10bf8677-13e7-5e14-88d3-e0c017ba7094
-- title:
--   Eigenprojection Matrices: cx quot orth
-- statement:
--   The Eigenprojection Matrices construction uses the cx quot orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L300-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxCutEP.lean#L300-L351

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
variable {n d : ℕ} {I : Type} (N : I → Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)

theorem Formalism.IndefR.Cx.EigenprojectionMatrices.cx_quot_orth (hA : A.PosDef) (adj : ∀ i, ∃ i', A * N i = (N i')ᴴ * A) (P : Matrix (Fin d) (Fin n) ℂ)
    (M : I → Matrix (Fin d) (Fin d) ℂ) (hPN : ∀ i, P * N i = M i * P) (hR : IsUnit (P * A⁻¹ * Pᴴ).det)
    (hc : Col.PairComm (linF N)) (hs : Col.SplitOver (linF N)) {C C' : (I → ℂ) → Prop} (hCC : ∀ y, C' y → ¬ C y)
    {u u' : Fin n → ℂ} (hu : u ∈ Col.eigSum (linF N) C) (hu' : u' ∈ Col.eigSum (linF N) C') :
    star (P *ᵥ u) ⬝ᵥ (P * A⁻¹ * Pᴴ)⁻¹ *ᵥ (P *ᵥ u') = 0 := by sorry

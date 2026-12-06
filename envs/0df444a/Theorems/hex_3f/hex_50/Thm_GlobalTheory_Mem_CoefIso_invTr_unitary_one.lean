-- Prove2me | Theorems.hex_3f.hex_50.Thm_GlobalTheory_Mem_CoefIso_invTr_unitary_one
-- name    : GlobalTheory.Mem.CoefIso.invTr_unitary_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:10:36.607479+00:00
-- url     : https://prove2.me/theorems/3f502dad-aa9f-5c11-85d4-187caa0ab651
-- title:
--   Coef Iso: inv Tr unitary one
-- statement:
--   The Coef Iso construction uses the inv Tr unitary one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InvTrUnitaryOne.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InvTrUnitaryOne.lean#L26-L39

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
import Definitions.hex_4c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdSideUnique
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_34.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfLine
import Definitions.hex_84.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvTrUnitaryOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.Mem GlobalTheory.Mem.R3
open scoped InnerProductSpace ComplexOrder Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.CoefIso

theorem GlobalTheory.Mem.CoefIso.invTr_unitary_one {n : ℕ} (U : GL (Fin n) ℂ) (hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * U = 1) :
    ((inside₂ ℂ n U : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) *
      ((inside₂ ℂ n U : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by sorry

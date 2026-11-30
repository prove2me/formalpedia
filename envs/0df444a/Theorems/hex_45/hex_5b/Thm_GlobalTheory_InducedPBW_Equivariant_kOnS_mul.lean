-- Prove2me | Theorems.hex_45.hex_5b.Thm_GlobalTheory_InducedPBW_Equivariant_kOnS_mul
-- name    : GlobalTheory.InducedPBW.Equivariant.kOnS_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:07:21.805807+00:00
-- url     : https://prove2.me/theorems/455b120a-82d0-5655-9363-d57780a0711a
-- title:
--   Equivariant: k On S mul
-- statement:
--   The Equivariant construction uses the k On S mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationEquivariant.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationEquivariant.lean#L45-L48

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Equivariant
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ}

theorem GlobalTheory.InducedPBW.Equivariant.kOnS_mul (Y : Mat p q) (P Q : MvPolynomial (PIx p q) ℂ) :
    kOnS Y (P * Q) = P * kOnS Y Q + Q * kOnS Y P := by sorry

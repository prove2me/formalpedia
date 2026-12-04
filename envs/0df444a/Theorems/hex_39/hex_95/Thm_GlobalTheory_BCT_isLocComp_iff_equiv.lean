-- Prove2me | Theorems.hex_39.hex_95.Thm_GlobalTheory_BCT_isLocComp_iff_equiv
-- name    : GlobalTheory.BCT.isLocComp_iff_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:28:57.128479+00:00
-- url     : https://prove2.me/theorems/39958b8e-abc9-548a-847a-e43e59a212bf
-- title:
--   BCT: is Loc Comp iff equiv
-- statement:
--   The BCT construction uses the is Loc Comp iff equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocCompIffEquiv.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocCompIffEquiv.lean#L65-L68

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_65.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocCompIffEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.BCT
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.isLocComp_iff_equiv {ρc : CuspSub E n} {w : Pl E} {σ : SmIrr (GLw n w)} (h : ρc.IsLocComp w σ)
    (τ : SmIrr (GLw n w)) : ρc.IsLocComp w τ ↔ Nonempty (τ.ρ.Equiv σ.ρ) := by sorry

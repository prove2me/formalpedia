-- Prove2me | Theorems.hex_3f.hex_f1.Thm_GlobalTheory_IrrSplitSub_cong_factor
-- name    : GlobalTheory.IrrSplitSub.cong_factor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:54:18.959886+00:00
-- url     : https://prove2.me/theorems/3ff19a6c-19f5-550b-93c6-56d3d62152a5
-- title:
--   Irr Split Sub: cong factor
-- statement:
--   The Irr Split Sub construction uses the cong factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubspaceTrivialOutsideSplitPlac.lean#L72-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubspaceTrivialOutsideSplitPlac.lean#L72-L174

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_52.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosets
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubspaceTrivialOutsideSplitPlac
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.IrrSplitSub
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.IrrSplitSub.cong_factor (s : SplitPlace L) (N : ℕ) (κ : GAf L n) (hκ : NG.Cong L n N κ) :
    ∃ x y : GAf L n, TrivOutside {s.v} x ∧ NG.Cong L n N x ∧ TrivOutside {s.v}ᶜ y ∧ NG.Cong L n N y ∧
      κ = x * y := by sorry

-- Prove2me | Theorems.hex_30.hex_cd.Thm_GlobalTheory_Unf_heisO_extX_zero
-- name    : GlobalTheory.Unf.heisO_extX_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:08:50.116041+00:00
-- url     : https://prove2.me/theorems/30cdfa95-5086-5327-a146-16c23fd263ee
-- title:
--   Unf: heis O ext X zero
-- statement:
--   The Unf construction uses the heis O ext X zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilActionLeviOriginEqCharScalar.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilActionLeviOriginEqCharScalar.lean#L36-L39

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_66.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittSourceMixedCoordHeisenbergRestrictionStatement
import Definitions.hex_f8.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometryStatement
import Definitions.hex_0b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionMixedCoordsRankZeroStatement
import Definitions.hex_f9.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviFactorScalarsAutomorphicCharactersStatement
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilActionLeviOriginEqCharScalar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf

theorem GlobalTheory.Unf.heisO_extX_zero {D : D7} (ψ : AddChar (AF D.host.F) ℂ) {S S₀ : HSp D} (T : HSp D) {ρ : ℕ} (d : HypDec S S₀ ρ)
    (f : WO S T → ℂ) : heisO ψ S T (d.extX T 0) f = f := by sorry

-- Prove2me | Theorems.hex_04.hex_8c.Thm_PositivityTheory_HtPt_Gb_finrank_lattice
-- name    : PositivityTheory.HtPt.Gb.finrank_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:05:10.035039+00:00
-- url     : https://prove2.me/theorems/048ca38e-d0c5-59d9-bfd5-c8a88fbaf69b
-- title:
--   Gb: finrank lattice
-- statement:
--   The Gb construction uses the finrank lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsFractionRingOfIntegers.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/IsFractionRingOfIntegers.lean#L19-L33

import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_5e.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsFractionRingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gb
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open scoped nonZeroDivisors

theorem PositivityTheory.HtPt.Gb.finrank_lattice {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
    (M : Submodule A Ω) (hM : M.IsLattice K) : finrank A M = finrank K Ω := by sorry

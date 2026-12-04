-- Prove2me | Theorems.hex_46.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_EisUnfold_Period_rat_sub__310c660db7ec
-- name    : P2M_GlobalTheory_CompanionTheory_EisUnfold_Period_rat_sub__310c660db7ec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:00:29.966899+00:00
-- url     : https://prove2.me/theorems/4675e6d9-6a27-54b7-9977-ea1feef4bb12
-- title:
--   P2 M Global Theory Companion Theory Eis Unfold Period rat sub  310c660db7ec: P2 M Global Theory Companion Theory Eis Unfold Period rat sub  310c660db7ec
-- statement:
--   The P2 M Global Theory Companion Theory Eis Unfold Period rat sub  310c660db7ec construction uses the P2 M Global Theory Companion Theory Eis Unfold Period rat sub  310c660db7ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSumPartialFourierUnfolding.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSumPartialFourierUnfolding.lean#L15-L18

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Definitions.hex_5e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSumPartialFourierUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold GlobalTheory.CompanionTheory.EisUnfold.Period
variable {D : D7}

theorem P2M_GlobalTheory_CompanionTheory_EisUnfold_Period_rat_sub__310c660db7ec {m n : ℕ} (p p₀ : Matrix (Fin m) (Fin n) D.host.E) :
    (rat (p - p₀) : Mx D m n) = rat p - rat p₀ := by sorry

alias «GlobalTheory».«CompanionTheory».«EisUnfold».«Period».«rat_sub'» := P2M_GlobalTheory_CompanionTheory_EisUnfold_Period_rat_sub__310c660db7ec

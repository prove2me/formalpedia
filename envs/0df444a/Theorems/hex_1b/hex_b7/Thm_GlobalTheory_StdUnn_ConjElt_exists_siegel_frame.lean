-- Prove2me | Theorems.hex_1b.hex_b7.Thm_GlobalTheory_StdUnn_ConjElt_exists_siegel_frame
-- name    : GlobalTheory.StdUnn.ConjElt.exists_siegel_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:26:39.964389+00:00
-- url     : https://prove2.me/theorems/1bb7526c-6f68-5ad3-b555-174b1bf5a042
-- title:
--   Conj Elt: exists siegel frame
-- statement:
--   The Conj Elt construction uses the exists siegel frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSiegelParabolicConjDoubledCompact.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSiegelParabolicConjDoubledCompact.lean#L92-L101

import Mathlib
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_47.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChangeTensorConjugationInvolutiveOfInvolution
import Definitions.hex_4c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockMatrixTwoByTwoFinStandardSkewMap
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHalfData
import Definitions.hex_09.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsLatticeFrameBcEq
import Definitions.hex_a0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulStkRowsZeroDiag
import Definitions.hex_29.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MapUnitsInvEqScal
import Definitions.hex_9d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramUnimodular
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSiegelParabolicConjDoubledCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.ConjElt

theorem GlobalTheory.StdUnn.ConjElt.exists_siegel_frame {D : D7} (A : HSp D) (μ : D.host.E) (hμ : IsSkew μ) (b : GL (Fin A.rank) (AE D))
    (M : GL (Fin (A.rank + A.rank)) (AE D))
    (hMg : adj M.1 * dblGram finSumFinEquiv (adj b.1 * gA A * b.1) * M.1 = incA D μ • rat (Jst D A.rank))
    (hMc : ∀ i j : Fin A.rank,
      M.1 (finSumFinEquiv (Sum.inr i : Fin A.rank ⊕ Fin A.rank)) (finSumFinEquiv (Sum.inl j : Fin A.rank ⊕ Fin A.rank)) =
      M.1 (finSumFinEquiv (Sum.inl i : Fin A.rank ⊕ Fin A.rank)) (finSumFinEquiv (Sum.inl j : Fin A.rank ⊕ Fin A.rank))) :
    ∃ p : siegel A, mt (dblSp A) p * (rat (Tm A μ) : Mx D (A.rank + A.rank) (A.rank + A.rank)) =
      (blkGL finSumFinEquiv (b, b) * M).1 := by sorry

-- Prove2me | Theorems.hex_38.hex_7f.Thm_GlobalTheory_Core_Rk_Dich_isotropic_diag
-- name    : GlobalTheory.Core.Rk.Dich.isotropic_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:26:45.225689+00:00
-- url     : https://prove2.me/theorems/387f2d87-5147-5ebe-8745-6d92be4a95dc
-- title:
--   Dich: isotropic diag
-- statement:
--   The Dich construction uses the isotropic diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecPairVecDiag.lean#L33-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulVecPairVecDiag.lean#L33-L57

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecPairVecDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Dich
open Matrix
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}

theorem GlobalTheory.Core.Rk.Dich.isotropic_diag {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A} {M : Matrix (Fin (n + n)) (Fin (n + n)) A}
    (hM : Formalism.UG.cT σ M * dblGram finSumFinEquiv J * M = dblGram finSumFinEquiv J) :
    Formalism.UG.cT σ (leviMat finSumFinEquiv M) * J * leviMat finSumFinEquiv M =
      Formalism.UG.cT σ (diagSnd M) * J * diagSnd M := by sorry

-- Prove2me | Theorems.hex_3e.hex_cc.Thm_GlobalTheory_SplitIdxDec_kill_of_supp
-- name    : GlobalTheory.SplitIdxDec.kill_of_supp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:15:54.270483+00:00
-- url     : https://prove2.me/theorems/3ecc2420-7cd6-5c82-8cea-ac85c30e7eb8
-- title:
--   Split Idx Dec: kill of supp
-- statement:
--   The Split Idx Dec construction uses the kill of supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexMovedHomLatticeEqProdHalvesSplitPlace.lean#L149-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexMovedHomLatticeEqProdHalvesSplitPlace.lean#L149-L153

import Mathlib
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfLat
import Definitions.hex_df.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMovedHomLatticeEqProdHalvesSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SplitHecke GlobalTheory.LFun.ConjPlace GlobalTheory.AdelicU GlobalTheory.LFun.SplitTie
noncomputable section
open GlobalTheory GlobalTheory.SplitIdxDec
open GlobalTheory.PlaceModel GlobalTheory.FinWeilO
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.SplitIdxDec.kill_of_supp {g : GA D T} {r ε : AE D} (hr0 : r * (ε + cA D ε) = 0)
    (hg' : ∀ i j, (ε + cA D ε) * (Formalism.L2.Theta.mt T g - 1) i j = (Formalism.L2.Theta.mt T g - 1) i j) :
    r • (Formalism.L2.Theta.mt T g - 1 : Matrix (Fin T.rank) (Fin T.rank) (AE D)) = 0 := by sorry

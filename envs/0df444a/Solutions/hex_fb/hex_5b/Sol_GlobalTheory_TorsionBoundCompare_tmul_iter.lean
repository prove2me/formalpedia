-- Prove2me | solution 1 for GlobalTheory.TorsionBoundCompare.tmul_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:25:32.970976+00:00
-- url     : https://prove2.me/submissions/a376c231-b91a-4a1b-a5a7-cec2865b0d97

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TorsionBoundCompare
theorem _root_.solution (LL : FinExt l) (k : ℕ) (x : WCb l) :
    (φRW LL)^[k] ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] x) = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (frobW l)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
end GlobalTheory.TorsionBoundCompare

-- Prove2me | Theorems.hex_1d.hex_3e.Thm_GlobalTheory_FamSmooth_contDiff_listProd
-- name    : GlobalTheory.FamSmooth.contDiff_listProd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:45:23.565158+00:00
-- url     : https://prove2.me/theorems/1d3ea597-70d7-5b50-8277-688765e1d285
-- title:
--   Fam Smooth: cont Diff list Prod
-- statement:
--   The Fam Smooth construction uses the cont Diff list Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamily.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVecHeadOfDerivativeFamily.lean#L27-L38

import Mathlib
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVecHeadOfDerivativeFamily
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
open scoped ContDiff
open GlobalTheory GlobalTheory.FamSmooth
variable {n : ℕ} {k : ℕ}

theorem GlobalTheory.FamSmooth.contDiff_listProd (fs : List ((Fin k → ℝ) → Mx n)) :
    letI := Matrix.linftyOpNormedRing (n := Fin n) (α := ℂ)
    letI := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n) (α := ℂ)
    (∀ f ∈ fs, ContDiff ℝ ∞ f) → ContDiff ℝ ∞ (fun t => (fs.map (· t)).prod) := by sorry

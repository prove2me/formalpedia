-- Prove2me | Theorems.hex_2f.hex_b0.Thm_GlobalTheory_EmbeddingJump_mat_apply
-- name    : GlobalTheory.EmbeddingJump.mat_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:52:29.801282+00:00
-- url     : https://prove2.me/theorems/2fb094fd-4423-55e0-9a35-531df46adf5e
-- title:
--   Embedding Jump: mat apply
-- statement:
--   The Embedding Jump construction uses the mat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TmulMemFilV.lean#L172-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TmulMemFilV.lean#L172-L181

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TmulMemFilV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EmbeddingJump
open GlobalTheory.DeRhamSymbol
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (J : ThetaL P AI)

theorem GlobalTheory.EmbeddingJump.mat_apply {n d : ℕ} (β : Fin n → Om l) (m : Fin n → Fin d → Fin d → ℚ_[l])
    (w : Fin d → PadicComplex l) (i : Fin d) :
    (∑ j, ((β j : Om l) : PadicComplex l) • Matrix.of (fun i k : Fin d =>
      algebraMap ℚ_[l] (PadicComplex l) (m j k i))).mulVec w i =
    ∑ k, ∑ j, ((β j * algebraMap ℚ_[l] (Om l) (m j k i) : Om l) : PadicComplex l) * w k := by sorry

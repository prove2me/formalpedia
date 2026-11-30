-- Prove2me | Theorems.hex_08.hex_03.Thm_GlobalTheory_T_finite_latticeCocycles_mod_uniformizer_pow
-- name    : GlobalTheory.T.finite_latticeCocycles_mod_uniformizer_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:36:43.989336+00:00
-- url     : https://prove2.me/theorems/0803ecea-3eb8-5902-97cf-9674e7fefd6f
-- title:
--   T: finite lattice Cocycles mod uniformizer pow
-- statement:
--   The T construction uses the finite lattice Cocycles mod uniformizer pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLatticeCocyclesModUniformizerPowStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLatticeCocyclesModUniformizerPowStatement.lean#L11-L12

import Mathlib
import Definitions.hex_36.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLatticeCocyclesModUniformizerPow
import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLatticeCocyclesModUniformizerPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_latticeCocycles_mod_uniformizer_pow : Formalism.GaloisCohomology.LocalTateDualityK → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ (A : GRep ↥(GK K) ℚ_[l] LL O) (LA : Lattice (O := O) A.ρ) (ϖ : O), Irreducible ϖ → ∀ (n : ℕ) (hI : StableSub LA (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA.T)), (quotientCocycles LA _ hI : Set (↥(GK K) → ↥LA.T ⧸ (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA.T))).Finite := by sorry

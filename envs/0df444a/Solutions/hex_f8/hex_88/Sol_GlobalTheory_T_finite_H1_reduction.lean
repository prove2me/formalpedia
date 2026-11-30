-- Prove2me | solution 1 for GlobalTheory.T.finite_H1_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:57:25.485134+00:00
-- url     : https://prove2.me/submissions/78960368-017b-42be-99c2-e892731eabc8

import Mathlib
import Definitions.hex_a3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1Reduction
import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDualPairingCyclotomic
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger
import Definitions.hex_ff.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1ReductionStatement
import Theorems.hex_95.hex_28.Thm_GlobalTheory_CocycleModPow_finite_H1Q_lpow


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ (A : GRep ↥(GK K) ℚ_[l] LL O) (LA : Lattice (O := O) A.ρ) (r : ℕ) (hI : StableSub LA (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T)), Finite (QuotientCohomology LA _ hI) := by
  first | exact @GlobalTheory.CocycleModPow.finite_H1Q_lpow | exact GlobalTheory.CocycleModPow.finite_H1Q_lpow | (intros; apply GlobalTheory.CocycleModPow.finite_H1Q_lpow <;> assumption)
end _root_.GlobalTheory.T

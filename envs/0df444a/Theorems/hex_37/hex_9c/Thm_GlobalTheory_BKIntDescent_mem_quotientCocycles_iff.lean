-- Prove2me | Theorems.hex_37.hex_9c.Thm_GlobalTheory_BKIntDescent_mem_quotientCocycles_iff
-- name    : GlobalTheory.BKIntDescent.mem_quotientCocycles_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:09:23.890426+00:00
-- url     : https://prove2.me/theorems/379cf5a8-bdb7-5559-8d9d-be370b565e69
-- title:
--   BKInt Descent: mem quotient Cocycles iff
-- statement:
--   The BKInt Descent construction uses the mem quotient Cocycles iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoAnnihilatorOfIntegralLocalDuality.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlochKatoAnnihilatorOfIntegralLocalDuality.lean#L93-L101

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_bc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralDualFunctionalStatement
import Definitions.hex_7c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryModIffForallTraceFormCoboundaryStatement
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlLatticeOfCoefficientLatticeStatement
import Definitions.hex_8c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeRestrictScalarsTraceFormStatement
import Definitions.hex_46.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoAnnihilatorOfIntegralLocalDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.BKIntDescent
variable {l : ℕ} [Fact l.Prime]
variable {K : FinExt l}
variable {LL O V : Type} [Field LL] [Algebra ℚ_[l] LL] [CommRing O] [Algebra O LL]
  [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V] [Module O V]
  [IsScalarTower O LL V] [Module ℤ_[l] V] [IsScalarTower ℤ_[l] ℚ_[l] V] {ρ : Representation LL ↥(GK K) V}

theorem GlobalTheory.BKIntDescent.mem_quotientCocycles_iff (L : Lattice (O := O) ρ) (LZ : Lattice (O := ℤ_[l]) (GlobalTheory.PstCoeff.resQ ρ))
    (q : (V ⧸ L.T) ≃+ (V ⧸ LZ.T)) (hq : ∀ v, q (Submodule.Quotient.mk v) = Submodule.Quotient.mk v)
    (c : ↥(GK K) → V ⧸ L.T) : c ∈ divisibleCocycles L ↔ (fun g => q (c g)) ∈ divisibleCocycles LZ := by sorry

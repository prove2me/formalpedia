-- Prove2me | solution 1 for GlobalTheory.DecomplFrob.frob_inclR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:33:06.524124+00:00
-- url     : https://prove2.me/submissions/8694f28f-bde8-4052-9c27-071c1e1615d2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_f6.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltSeparatedCompleteEpsilonRootSubOne
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Theorems.hex_22.hex_cb.Thm_GlobalTheory_DecomplFrob_frobW_inclW
import Theorems.hex_02.hex_2c.Thm_GlobalTheory_Decompl_crd_inclR
import Theorems.hex_83.hex_30.Thm_GlobalTheory_Decompl_crd_sum
import Theorems.hex_4e.hex_ce.Thm_GlobalTheory_Decompl_ext_crd
import Theorems.hex_be.hex_d6.Thm_P2M_GlobalTheory_Decompl_crd__RW_7bfa59b99520


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DecomplFrob
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.DecomplFrob
theorem _root_.solution (LL : FinExt l) (a : RA LL) :
    ∃ a' : RA LL, φRW LL (inclR LL a) = inclR LL a' := by
  refine ⟨∑ j, basisO LL j ⊗ₜ[ℤ_[l]]
    WittVector.map (frobenius (OCb l) l) (crd (basisO LL) j a), ext_crd (basisO LL) fun i => ?_⟩
  rw [crd_φRW, crd_inclR, crd_inclR, crd_sum, frobW_inclW]
end GlobalTheory.DecomplFrob

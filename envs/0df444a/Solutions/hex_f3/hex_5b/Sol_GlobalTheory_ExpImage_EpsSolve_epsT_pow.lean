-- Prove2me | solution 1 for GlobalTheory.ExpImage.EpsSolve.epsT_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:53.117655+00:00
-- url     : https://prove2.me/submissions/a3570c6d-a68f-4c87-82aa-19d9c05cd70a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_ac.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfIsHausdorff
import Definitions.hex_1b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSolFiltered
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_a5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinf
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_1e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfCocycleSolutionTeichmullerEpsilonRootPow
import Theorems.hex_98.hex_2c.Thm_P2M_GlobalTheory_ExpImage_EpsSolve__root_pow_eq_e922c31641e6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage GlobalTheory.ExpImage.EpsSolve
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.ExpImage.EpsSolve
theorem _root_.solution (s : ℕ) : epsT AI s ^ (l ^ s) = 1 + AI.μ := by
  rw [epsT, ← map_pow, εroot_pow_eq, LocAinf.μ]
  ring
end GlobalTheory.ExpImage.EpsSolve

-- Prove2me | solution 1 for GlobalTheory.T.dualExponential_image_contains_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:27:56.488455+00:00
-- url     : https://prove2.me/submissions/238bc7e3-f42d-40df-a2ce-9a2fc65c01e0

import Mathlib
import Definitions.hex_ba.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialImageContainsLattice
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_8a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialImageContainsLatticeStatement
import Theorems.hex_19.hex_5d.Thm_GlobalTheory_ExpImage_expStar_image
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ), Lev l s → ∀ e : ℕ, ∀ α : Om l, α ∈ Ks K s → ‖α‖ ≤ 1 → ∃ z : GQ l → ℚ_[l], (∀ σ ∈ Gj K s, ‖z σ‖ ≤ 1) ∧ ExpStar D.loc (Gj K s) e z ((l : Om l) ^ (betaE l s e) * α) := by
  first | exact @GlobalTheory.ExpImage.expStar_image | exact GlobalTheory.ExpImage.expStar_image | (intros; apply GlobalTheory.ExpImage.expStar_image <;> assumption)

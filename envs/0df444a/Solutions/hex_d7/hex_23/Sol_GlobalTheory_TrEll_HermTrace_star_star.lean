-- Prove2me | solution 1 for GlobalTheory.TrEll.HermTrace.star_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:06:06.404726+00:00
-- url     : https://prove2.me/submissions/963ee455-7dd7-4a18-851f-764dbcf95038

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_c0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryTorusTraceFormOfHermitian
import Theorems.hex_30.hex_ae.Thm_GlobalTheory_TrEll_HermTrace_fld_induction
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45
import Theorems.hex_2c.hex_a2.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_star__algebraMap_672790dfa340


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.HermTrace
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.TrEll.HermTrace
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (P : PPol σ n) (l : Fld P) : star' P (star' P l) = l := by
  induction l using fld_induction with
  | h0 e => rw [star'_algebraMap, star'_algebraMap, hσ]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmul a ha => rw [map_mul, map_mul, ha, star'_alpha, map_inv₀, star'_alpha, inv_inv]
end GlobalTheory.TrEll.HermTrace

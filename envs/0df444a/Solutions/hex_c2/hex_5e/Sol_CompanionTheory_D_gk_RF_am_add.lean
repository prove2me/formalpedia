-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.am_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:21:36.017462+00:00
-- url     : https://prove2.me/submissions/44f1cc7e-9c87-45d6-94f5-eba500ea0fda

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_f2.hex_73.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RealParabolicDecomposition
import Theorems.hex_a4.hex_a2.Thm_CompanionTheory_D_gk_RF_IsPr_sq
import Theorems.hex_e9.hex_10.Thm_CompanionTheory_D_gk_RF_expand
import Theorems.hex_d3.hex_30.Thm_CompanionTheory_D_gk_RF_q_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped ComplexOrder
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.REAL
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} {W : Submodule ℂ (Fin n → ℂ)}
variable {ε : Fin n → Bool} {p : Matrix (Fin n) (Fin n) ℂ}
namespace CompanionTheory.D.gk.RF
theorem _root_.solution (hW : Isot (Jm ε) W) (hp : IsPr W p) (s t : ℝ) : am (Jm ε) p (s + t) = am (Jm ε) p s * am (Jm ε) p t := by
  obtain ⟨h1, h2, h3⟩ := q_facts hW hp
  rw [am, am, am, expand hp.sq h1 h2 h3, neg_add, Real.exp_add, Real.exp_add]
  congr 2
  · congr 1; push_cast; ring
  · push_cast; ring
end CompanionTheory.D.gk.RF

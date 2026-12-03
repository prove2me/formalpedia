-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.pJp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:49:24.310349+00:00
-- url     : https://prove2.me/submissions/600db972-d120-4c15-aad4-117594456a6e

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_f2.hex_73.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RealParabolicDecomposition
import Theorems.hex_fe.hex_fd.Thm_CompanionTheory_D_gk_RF_mat_extF
import Theorems.hex_5d.hex_c8.Thm_CompanionTheory_D_gk_RF_IsPr_kill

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
theorem _root_.solution (hW : Isot (Jm ε) W) (hp : IsPr W p) : p * Jm ε * p = 0 :=
  mat_extF fun z => by rw [← mulVec_mulVec, ← mulVec_mulVec, hp.kill (hW (hp.2.1 z)), zero_mulVec]
end CompanionTheory.D.gk.RF

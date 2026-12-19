-- Prove2me | solution 2 for GlobalTheory.HWL.exists_hw_fon_cmp_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T06:56:55.519158+00:00
-- url     : https://prove2.me/submissions/28d3e9de-4fdc-4a01-9b1d-ad408e808b44

import Mathlib
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BhattScholzeCoefficientsOfPadicIntLatticesStatement
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwFonCmpTies
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachFunctorComparisonOfBhattScholze
import Theorems.hex_68.hex_5b.Thm_GlobalTheory_HWL_exists_hw_fon_cmp_ties
import Theorems.hex_9c.hex_27.Thm_GlobalTheory_T_bhattScholze_coefficients_of_padicInt_lattices


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.HWL
namespace GlobalTheory.HWL
theorem _root_.solution : GlobalTheory.Published.BhattScholzeIntegral →
    ∀ D : D7, ∃ (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Nonempty (CmpOf D.loc D.locA HW F) := by
  intro hI D
  obtain ⟨H, F, hC, -⟩ := exists_hw_fon_cmp_ties (GlobalTheory.T.bhattScholze_coefficients_of_padicInt_lattices hI) D.loc D.locA D.locT
  exact ⟨H, F, hC⟩
end GlobalTheory.HWL

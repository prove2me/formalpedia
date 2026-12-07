-- Prove2me | solution 1 for GlobalTheory.LTPeriodKerSq.intToOC_mem_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:58.953968+00:00
-- url     : https://prove2.me/submissions/4a0beaf8-e5a7-4b2a-a69a-87a503b80992

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodThetaKernel
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.Prism IsLocalRing
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.LTPeriodKerSq
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.LTPeriodKerSq
theorem _root_.solution {π : ↥(OL K)} (hπ : Irreducible π) : intToOC K π ∈ maximalIdeal (OC l) := by
  obtain ⟨n, hn⟩ := GlobalTheory.AinfK.exists_l_dvd_pow hπ
  have h1 := map_dvd (intToOC K) hn
  rw [map_natCast, map_pow] at h1
  by_contra h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at h
  exact (inferInstance : Fact ¬IsUnit ((l : ℕ) : OC l)).out (isUnit_of_dvd_unit h1 (h.pow _))
end GlobalTheory.LTPeriodKerSq

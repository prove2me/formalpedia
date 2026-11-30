-- Prove2me | solution 1 for GlobalTheory.HermNbr.nb_unit_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:31:11.34735+00:00
-- url     : https://prove2.me/submissions/4077af53-2032-4286-bb05-ff54f3fdc90d

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Theorems.hex_6c.hex_65.Thm_GlobalTheory_HermNbr_unit_mul_mem_iff
import Theorems.hex_81.hex_ec.Thm_GlobalTheory_HermNbr_hf_algSmul_left
import Theorems.hex_19.hex_57.Thm_GlobalTheory_HermNbr_mem_perp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.HermNbr
theorem _root_.solution (c : O ≃+* O) (cK : K ≃+* K)
    (hcK : ∀ x, cK (algebraMap O K x) = algebraMap O K (c x))
    {J : Matrix (Fin r) (Fin r) K} {L : Submodule O (Fin r → K)} {v : Fin r → K}
    {b : O} (hb : IsUnit b) : nb cK J L (b • v) = nb cK J L v := by
  have hp : perp cK J L (b • v) = perp cK J L v := by
    ext x
    rw [mem_perp, mem_perp, hf_algSmul_left, hcK]
    obtain ⟨u, hu⟩ := hb.map c
    rw [← hu, unit_mul_mem_iff]
  unfold nb
  rw [hp, Submodule.span_singleton_smul_eq hb]
end GlobalTheory.HermNbr

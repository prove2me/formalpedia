-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.mul_apply_super
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:43.82942+00:00
-- url     : https://prove2.me/submissions/a96ce414-1785-49ee-928e-fe749208229f

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {R : Type} [CommRing R] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {u c : GL (Fin m) R} (hu : u ∈ unipB R (Fin m)) (hc : c ∈ unipB R (Fin m))
    {i j : Fin m} (hij : j.val = i.val + 1) :
    ((u * c : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) i j =
      (u : Matrix (Fin m) (Fin m) R) i j + (c : Matrix (Fin m) (Fin m) R) i j := by
  obtain ⟨hu0, hu1⟩ := (mem_unipB _).1 hu
  obtain ⟨hc0, hc1⟩ := (mem_unipB _).1 hc
  have hne : i ≠ j := by intro h; subst h; omega
  rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_add i j hne]
  · rw [hu1, hc1, one_mul, mul_one, add_comm]
  · rintro l ⟨hli, hlj⟩
    rcases lt_or_gt_of_ne hli with h | h
    · rw [hu0 i l h, zero_mul]
    · have hjl : j < l := by
        have h1 := Fin.val_ne_of_ne hlj
        rw [Fin.lt_def] at h ⊢
        omega
      rw [hc0 l j hjl, mul_zero]
end DiscreteGroups.sglob.DzType

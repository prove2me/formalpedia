-- Prove2me | solution 1 for LateralTheory.E.LeafRelPf.conn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:46:32.056294+00:00
-- url     : https://prove2.me/submissions/784707e4-fde2-4e32-93ca-462d66234bdd

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Theorems.hex_7e.hex_10.Thm_LateralTheory_E_LeafRelPf_core_inj
import Theorems.hex_1e.hex_70.Thm_LateralTheory_E_LeafRelPf_core_surj
import Theorems.hex_33.hex_00.Thm_LateralTheory_E_LeafRelPf_core_E
import Theorems.hex_f3.hex_f7.Thm_LateralTheory_E_LeafRelPf_sub_iff
import Theorems.hex_ec.hex_52.Thm_LateralTheory_E_LeafRelPf_inj_iff
import Theorems.hex_b2.hex_c4.Thm_LateralTheory_E_LeafRelPf_surj_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRelPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {A B : CochainComplex C ℤ} (φ : A ⟶ B)
  [HomologicalComplex.HasHomotopyCofiber φ] (M : CochainComplex C ℤ)
namespace LateralTheory.E.LeafRelPf
theorem _root_.solution (c : ℤ) :
    (∀ n : ℤ, (n < c - 1 → Function.Bijective (cpre (Cocycle.ofHom φ) M n n (zero_add n))) ∧
      (n < c → Function.Injective (cpre (Cocycle.ofHom φ) M n n (zero_add n)))) ↔
      ∀ n < c, Subsingleton (CohomologyClass (mappingCone φ) M n) := by
  constructor
  · intro h n hn
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    rw [sub_iff M _ (p + 1) p rfl]
    exact core_E φ M p (p - 1) (by omega) ((inj_iff φ M (p + 1) p rfl).1 ((h (p + 1)).2 hn))
      ((surj_iff φ M p (p - 1) (by omega)).1 ((h p).1 (by omega)).2)
  · intro h n
    have hinj : n < c → Function.Injective (cpre (Cocycle.ofHom φ) M n n (zero_add n)) := fun hn =>
      (inj_iff φ M n (n - 1) (by omega)).2 (core_inj φ M n (n - 1) (by omega)
        ((sub_iff M _ n (n - 1) (by omega)).1 (h n hn)))
    refine ⟨fun hn => ⟨hinj (by omega), ?_⟩, hinj⟩
    exact (surj_iff φ M n (n - 1) (by omega)).2 (core_surj φ M n (n - 1) (by omega)
      ((sub_iff M _ (n + 1) n rfl).1 (h (n + 1) (by omega))))
end LateralTheory.E.LeafRelPf

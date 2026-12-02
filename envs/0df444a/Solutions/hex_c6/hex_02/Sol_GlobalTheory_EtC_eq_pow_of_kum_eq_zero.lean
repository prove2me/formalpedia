-- Prove2me | solution 1 for GlobalTheory.EtC.eq_pow_of_kum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T14:06:03.366851+00:00
-- url     : https://prove2.me/submissions/986492bb-88b6-45a4-b3e9-1ce49c3d3300

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKummerBoundaryEtaleCohomologyStatement
import Definitions.hex_3c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeZeroSectionClassPropertiesStatement
import Definitions.hex_0c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnits
import Definitions.hex_e0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqPowOfKummerClassOfUnitEqZero
import Theorems.hex_91.hex_ab.Thm_GlobalTheory_EtC_KumZero_isUnit_top
import Theorems.hex_ef.hex_70.Thm_GlobalTheory_EtC_KumZero_inv_sch
import Theorems.hex_b4.hex_45.Thm_GlobalTheory_EtC_KumZero_unitSec_injective
import Theorems.hex_99.hex_9a.Thm_GlobalTheory_EtC_KumZero_unitSec_surjective
import Theorems.hex_2e.hex_c6.Thm_GlobalTheory_EtC_KumZero_map_q_unitSec
import Theorems.hex_31.hex_d3.Thm_GlobalTheory_T_degreeZeroSectionClass_properties
import Theorems.hex_ae.hex_f0.Thm_GlobalTheory_T_exists_kummer_boundary_etale_cohomology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumZero
namespace GlobalTheory.EtC.KumZero
namespace _root_.GlobalTheory.EtC
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], IsUnit (q : A) →
    ∀ u : (Γ(Spec (CommRingCat.of A), ⊤))ˣ, kum q u = 0 → ∃ v, u = v ^ q := by
  intro q _ A _ hq u hu
  have hX := isUnit_top hq
  obtain ⟨κ, -, bd, -, hex, ⟨s, hs⟩, -⟩ := GlobalTheory.T.exists_kummer_boundary_etale_cohomology q
  have h1 : bd (sch.obj (Spec (CommRingCat.of A))) 0 (secClass Gm (unitSec u)) = 0 := by
    rw [hs _ u hX, hu, smul_zero]
  obtain ⟨y, hy⟩ := ((hex _ (inv_sch hX) 0).1 _).1 h1
  have hsc := GlobalTheory.T.degreeZeroSectionClass_properties ℤ Gm (Spec (CommRingCat.of A))
  obtain ⟨b, rfl⟩ := hsc.2.1.2 y
  rw [hsc.2.2.2.2] at hy
  have hb := hsc.2.1.1 hy
  obtain ⟨v, rfl⟩ := unitSec_surjective b
  rw [map_q_unitSec] at hb
  exact ⟨v, (unitSec_injective hb).symm⟩
end _root_.GlobalTheory.EtC
end GlobalTheory.EtC.KumZero

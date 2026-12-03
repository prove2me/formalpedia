-- Prove2me | solution 1 for P2M_GlobalTheory_MemLoc_PhiFix__A_zA_ad608dc969ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:50:51.774012+00:00
-- url     : https://prove2.me/submissions/57d22ff5-76ba-4648-bbc1-5ecd558a7030

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt
import Theorems.hex_a6.hex_ba.Thm_PadicIntHomExt_Bridge_padicInt_hom_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
namespace GlobalTheory.MemLoc.PhiFix
private theorem padicInt_hom_ext (l : ℕ) [Fact l.Prime] {R : Type} [CommRing R]
    (hH : IsHausdorff (Ideal.span {(l : R)}) R) (f g : ℤ_[l] →+* R) (z : ℤ_[l]) : f z = g z := by
  refine sub_eq_zero.1 (hH.haus _ fun n => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n z)
  have h1 := congrArg f hy
  have h2 := congrArg g hy
  rw [map_sub, map_natCast, map_mul, map_pow, map_natCast] at h1 h2
  exact ⟨f y - g y, by linear_combination h1 - h2⟩
variable (l : ℕ) [Fact l.Prime]
end GlobalTheory.MemLoc.PhiFix
namespace GlobalTheory.MemLoc
end GlobalTheory.MemLoc
end

set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiFix
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.MemLoc.PhiFix
theorem _root_.solution (z : ℤ_[l]) : Per.φA l (Per.zA l z) = Per.zA l z :=
  padicInt_hom_ext l inferInstance ((Per.φA l).comp (Per.zA l)) (Per.zA l) z
end GlobalTheory.MemLoc.PhiFix

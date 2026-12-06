-- Prove2me | solution 2 for GlobalTheory.TateChiQ.chiZ_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:28.448266+00:00
-- url     : https://prove2.me/submissions/55588cf3-ba15-4269-895c-35207449ff1f

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_2c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeRhamFilGradedSymbolToTateTwist
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_b7.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormOfVOne
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateNoTwistedInvariantsComplexPadic
import Theorems.hex_6d.hex_59.Thm_GlobalTheory_TateChiQ_chiZ_coe
import Theorems.hex_55.hex_47.Thm_GlobalTheory_MemLoc_TateTwist_Vz_stable
import Theorems.hex_5a.hex_b9.Thm_GlobalTheory_MemLoc_TateTwist_bound
import Theorems.hex_fe.hex_03.Thm_GlobalTheory_MemLoc_TateTwist_decomp
import Theorems.hex_b3.hex_1d.Thm_GlobalTheory_MemLoc_TateTwist_le_natDegree
import Theorems.hex_f2.hex_bc.Thm_GlobalTheory_MemLoc_TateTwist_pow_mem_Fz
import Theorems.hex_c3.hex_1d.Thm_P2M_GlobalTheory_MemLoc_TateTwist__C_algebraMap_2466d7673880
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.TateChiQ
open GlobalTheory.MemLoc
open GlobalTheory.MemLoc.TateTwist (Fz Vz bound decomp Vz_stable le_natDegree pow_mem_Fz σC_algebraMap)
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TateChiQ
theorem _root_.solution (P : LocPrime l) (g : GQ l) (m : ℕ) (x : Om l) (hx : x ^ (l ^ m) = 1) :
    g x = x ^ (PadicInt.toZModPow m (chiZ P g : ℤ_[l])).val := by
  obtain ⟨a, ha, hga⟩ := P.χQ_cyc g m x hx
  have h1 : ‖(chiZ P g : ℤ_[l]) - (a : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) := by
    rw [PadicInt.norm_def, PadicInt.coe_sub, chiZ_coe, PadicInt.coe_natCast]
    exact ha
  have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h1
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at h2
  rw [h2, ZMod.val_natCast, hga, ← pow_eq_pow_mod a hx]
end GlobalTheory.TateChiQ

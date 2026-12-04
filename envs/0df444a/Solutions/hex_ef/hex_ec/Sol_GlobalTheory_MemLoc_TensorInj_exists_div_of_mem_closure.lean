-- Prove2me | solution 1 for GlobalTheory.MemLoc.TensorInj.exists_div_of_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:31.115496+00:00
-- url     : https://prove2.me/submissions/dde1033d-b473-4bd3-964c-db6fedb443c9

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_99.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcrisEqAcrisLocalizationPeriodT
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_52.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowNorm
import Definitions.hex_f6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisLinearDisjointStatement
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_c5.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeKurOfNorm
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TensorInj
namespace GlobalTheory.MemLoc.TensorInj
theorem _root_.solution {A D : Type} [CommRing A] [Field D] (g : A →+* D) {y : D}
    (hy : y ∈ Subfield.closure (Set.range g)) (h0 : y ≠ 0) : ∃ a b : A, b ≠ 0 ∧ g a = y * g b := by
  obtain ⟨p, hp, q, hq, e⟩ := Subfield.mem_closure_iff.1 hy
  have hr : Subring.closure (Set.range g) = g.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hr] at hp hq
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  have hb : g b ≠ 0 := fun h => h0 (by rw [← e, h, div_zero])
  refine ⟨a, b, fun h => hb (by rw [h, map_zero]), ?_⟩
  rw [← e, div_mul_cancel₀ _ hb]
end GlobalTheory.MemLoc.TensorInj

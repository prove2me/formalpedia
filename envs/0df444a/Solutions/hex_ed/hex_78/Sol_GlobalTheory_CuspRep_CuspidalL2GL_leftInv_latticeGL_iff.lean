-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.leftInv_latticeGL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:22:47.16267+00:00
-- url     : https://prove2.me/submissions/a0082bd8-1343-4010-8cfc-8ac19f4f93ac

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.OpTrace GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.CuspidalL2GL
theorem _root_.solution {X : Type*} {φ : GA E a → X} : LeftInv (latticeGL E a) φ ↔
    (∀ γ g, φ (ratGL E a γ * g) = φ g) ∧ ∀ (n : ℤ) g, φ (splitCentre E a n * g) = φ g :=
  ⟨fun h => ⟨fun γ => h _ (ratGL_mem_latticeGL γ), fun n => h _ (splitCentre_intCast (E := E) (a := a) n ▸ zpow_mem_latticeGL n)⟩,
    fun h γ hγ g => by
      obtain ⟨γ, n, rfl⟩ := mem_latticeGL_iff.1 hγ
      rw [mul_assoc, h.1, ← splitCentre_intCast, h.2]⟩
end GlobalTheory.CuspRep.CuspidalL2GL

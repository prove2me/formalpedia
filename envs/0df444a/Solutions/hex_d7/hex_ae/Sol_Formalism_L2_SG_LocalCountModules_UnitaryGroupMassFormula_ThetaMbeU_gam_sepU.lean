-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.gam_sepU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:51.576995+00:00
-- url     : https://prove2.me/submissions/d9f26c46-e71d-43a4-a897-5404f59e7fe8

import Definitions.hex_f7.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_HOmPOmPU
import Definitions.hex_0e.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_MemSpanOfSharpU
import Theorems.hex_c5.hex_49.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_mkW_decompU
import Theorems.hex_01.hex_e4.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_mem_span_of_sharpU
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ea.hex_bf.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem
import Theorems.hex_c5.hex_e6.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_z_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
theorem _root_.solution {t₁ t₂ : Term V M r} (hg₁ : GoodU H t₁) (hg₂ : GoodU H t₂) (hT : t₂.T = t₁.T)
    (hν : nuU H t₂.f t₂.f' = nuU H t₁.f t₁.f')
    (φ : H.Wb t₁.f ≃ₗ[E] H.Wb t₂.f)
    (hz : φ (H.mkW t₁.f ⟨_, z_mem H t₁.f t₁.T hg₁.2.1⟩) = H.mkW t₂.f ⟨_, z_mem H t₂.f t₂.T hg₂.2.1⟩)
    (ho : φ (H.mkW t₁.f ⟨_, omP_mem H t₁.f t₁.f' hg₁.2.2.2.1⟩) =
      H.mkW t₂.f ⟨_, omP_mem H t₂.f t₂.f' hg₂.2.2.2.1⟩) :
    ∀ p ∈ Gam H t₁, ∀ q ∈ Gam H t₂, PcU H hg₂ q.2 = PcU H hg₁ p.2 → q.2 = φ p.2 := by
  intro p hp q hq hc
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  have e1 : H.h (w : V) (t₂.f (Fin.last r)) = H.h (u : V) (t₁.f (Fin.last r)) := congrArg Prod.fst hc
  have e2 : H.h (w : V) (omP H t₂.f t₂.f') = H.h (u : V) (omP H t₁.f t₁.f') := congrArg Prod.snd hc
  have hα : alU H t₂.f t₂.f' t₂.T (w : V) = alU H t₁.f t₁.f' t₁.T (u : V) := by
    unfold alU
    rw [hT, hν, e1, e2]
  have hβ : H.h (w : V) (t₂.f (Fin.last r)) + algebraMap F E t₂.T * alU H t₂.f t₂.f' t₂.T (w : V) =
      H.h (u : V) (t₁.f (Fin.last r)) + algebraMap F E t₁.T * alU H t₁.f t₁.f' t₁.T (u : V) := by
    rw [e1, hα, hT]
  show H.mkW t₂.f ⟨w, hw⟩ = φ (H.mkW t₁.f ⟨u, hu⟩)
  rw [mkW_decompU H t₂.f t₂.f' t₂.T t₂.T' hg₂.2.1 hg₂.2.2.1 hg₂.2.2.2.1 hg₂.2.2.2.2 ⟨w, hw⟩
      (mem_span_of_sharpU H hg₂ w),
    mkW_decompU H t₁.f t₁.f' t₁.T t₁.T' hg₁.2.1 hg₁.2.2.1 hg₁.2.2.2.1 hg₁.2.2.2.2 ⟨u, hu⟩
      (mem_span_of_sharpU H hg₁ u),
    map_add, map_smul, map_smul, hz, ho, hβ, hα]
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU

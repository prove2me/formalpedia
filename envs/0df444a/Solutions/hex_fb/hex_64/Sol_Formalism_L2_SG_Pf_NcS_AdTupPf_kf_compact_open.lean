-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.AdTupPf.kf_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:34.772235+00:00
-- url     : https://prove2.me/submissions/8a74c8c0-abab-4222-938b-ddf6f1bea303

import Mathlib
import Definitions.hex_75.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitSk
import Definitions.hex_86.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousMeasureSplitting
import Definitions.hex_70.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousHAIff
import Definitions.hex_52.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_MemSpanRIffSplit
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_89.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoAF
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_64.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdG
import Definitions.hex_f7.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousCrdAllSymm
import Definitions.hex_f6.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactStabGLHat
import Definitions.hex_98.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSAdTup
import Theorems.hex_41.hex_4b.Thm_MassDataMassesW_KCptW_isCompact_stabGLHat
import Theorems.hex_ce.hex_7c.Thm_MassDataMassesW_KCptW_isOpen_stabGLHat
import Theorems.hex_20.hex_76.Thm_MassDataMassesW_KCptW_kf_iff
import Theorems.hex_15.hex_83.Thm_MassDataMassesW_KCptW_latHatCompact_of
import Theorems.hex_26.hex_dc.Thm_MassDataMassesW_KCptW_latHatOpen_of
import Theorems.hex_d4.hex_68.Thm_MassDataMassesW_KCptW_stdHatCompact_holds
import Theorems.hex_fd.hex_fd.Thm_MassDataMassesW_KCptW_stdHatOpen_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.AdTupPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField IsDedekindDomain MeasureTheory Topology
open Formalism.L2.SG.Pf.NcS.SplitSk
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace Formalism.L2.SG.Pf.NcS.AdTupPf
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L) :
    IsCompact (Kf σ J (L : Set (Fin n → E)) : Set (HA (Af F) σ J)) ∧
      IsOpen (Kf σ J (L : Set (Fin n → E)) : Set (HA (Af F) σ J)) := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have hO : MassDataMassesW.KCptW.LatHatOpen :=
    MassDataMassesW.KCptW.latHatOpen_of @MassDataMassesW.KCptW.stdHatOpen_holds
  have hC : MassDataMassesW.KCptW.LatHatCompact :=
    MassDataMassesW.KCptW.latHatCompact_of @MassDataMassesW.KCptW.stdHatCompact_holds
  have hMo := hO (F := F) L hL.span_eq_top hL.fg
  have hMc := hC (F := F) L hL.span_eq_top hL.fg
  have eK : (Kf σ J (L : Set (Fin n → E)) : Set (HA (Af F) σ J)) =
      incAf σ J ⁻¹' MassDataMassesW.KCptW.stabGLHat (F := F) (L : Set (Fin n → E)) := by
    ext g
    exact MassDataMassesW.KCptW.kf_iff σ J _ g
  have hinc : Continuous (incAf σ J) := continuous_subtype_val
  rw [eK]
  refine ⟨?_, (MassDataMassesW.KCptW.isOpen_stabGLHat L hMc hMo).preimage hinc⟩
  exact (PI.AdicCompletionValuation.isClosed_HR (Af F) σ J).isClosedEmbedding_subtypeVal.isCompact_preimage
    (MassDataMassesW.KCptW.isCompact_stabGLHat L hL.span_eq_top hMc)
end Formalism.L2.SG.Pf.NcS.AdTupPf

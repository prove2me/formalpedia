-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.piInf_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:47:39.91848+00:00
-- url     : https://prove2.me/submissions/ae82377f-6aac-4c50-853b-d4ca3d08897b

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_88.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqSumWeilComponentsAddTwoSmulLattice
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {X : Spc F E n}
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {w : InfinitePlace F} (τ : EmbOver E w) (v : Pl F) (x : AE F E) : piInf τ (idem F v • x) = 0 := by
  rw [Algebra.smul_def, map_mul]
  have : piInf τ (algebraMap (AF F) (AE F E) (idem F v)) = 0 := by
    show infEmb τ (compInf F E w (idem F v ⊗ₜ[F] (1 : E))) = 0
    have : compInf F E w (idem F v ⊗ₜ[F] (1 : E)) = evInf F w (idem F v) ⊗ₜ[F] (1 : E) := rfl
    rw [this, show evInf F w (idem F v) = 0 from map_zero (GlobalTheory.AutFunCompare.evW w), TensorProduct.zero_tmul, map_zero]
  rw [this, zero_mul]
end PositivityTheory.ThKG.Loc.Cone

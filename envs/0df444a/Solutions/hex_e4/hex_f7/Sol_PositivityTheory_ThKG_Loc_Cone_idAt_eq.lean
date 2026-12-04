-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.idAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:57:38.601583+00:00
-- url     : https://prove2.me/submissions/0b3229f6-998d-4a48-a5a4-e8bd43c2b29f

import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Definitions.hex_5c.hex_9e.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubTate
import Definitions.hex_d2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrdLEqNegLog
import Definitions.hex_a6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormCmExtensionSplitPlaceEqZpow
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f2.hex_ea.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ContinuousFc
import Theorems.hex_b3.hex_1b.Thm_PositivityTheory_ThKG_Loc_Cone_coe_PI_io
import Theorems.hex_a8.hex_27.Thm_Formalism_IndefR_Mult_mem_part
import Theorems.hex_51.hex_29.Thm_PositivityTheory_ThKG_Fub_mem_part
import Theorems.hex_8a.hex_b7.Thm_PositivityTheory_ThKG_Loc_Cone_fix_iff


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
open PositivityTheory.ThKG.Fub GlobalTheory.Doubling
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
attribute [local instance] id_lc id_sc id_borel
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {R : Type} [Zero R] (ev : AF F → R) {a : AF F} (h : a * a = a) (hat : ∀ z : AE F E, At ev z ↔ a • z = z) :
    idAt E ev = part PI ⊤ (io a) := by
  have : {l : (AE F E)ˣ | At ev ((l : AE F E) - 1)} = ((part PI ⊤ (io a) : Subgroup (AE F E)ˣ) : Set (AE F E)ˣ) := Set.ext fun l => by
    show At ev ((l : AE F E) - 1) ↔ l ∈ part PI ⊤ (io a)
    rw [hat, fix_iff, ← coe_PI_io h, mem_part]
    exact ⟨fun e => ⟨trivial, Units.ext e⟩, fun e => congrArg Units.val e.2⟩
  rw [idAt, this, Subgroup.closure_eq]
end PositivityTheory.ThKG.Loc.Cone

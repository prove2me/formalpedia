-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Inert.mulVec_latHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:40:15.778754+00:00
-- url     : https://prove2.me/submissions/7a3290ba-7d13-45f9-a7e6-2ac78b3ad95a

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Definitions.hex_5b.hex_79.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairAlg
import Definitions.hex_0f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharactersAgreeInertUnramified
import Definitions.hex_6c.hex_e4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertA
import Theorems.hex_f5.hex_34.Thm_GlobalTheory_ThK_Dbl_Inert_latW_le
import Theorems.hex_b1.hex_c0.Thm_GlobalTheory_ThK_Dbl_Inert_idem_mem
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_dd.hex_c8.Thm_GlobalTheory_Orb_SplitAt_idem_mem
import Theorems.hex_c6.hex_07.Thm_PositivityTheory_ThKH_Iwas_at_mulVec_left
import Theorems.hex_d1.hex_68.Thm_PositivityTheory_ThKH_Locrep_idem_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Inert
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.LFun.InertChart PositivityTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locpair PositivityTheory.ThKH.Locrep
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt)
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} {Y : Spc F E n}
omit [NumberField E]
namespace GlobalTheory.ThK.Dbl.Inert
theorem _root_.solution {N : Matrix (Fin n) (Fin n) (AE F E)} (hN : At (evFin F v) N) (h : ∀ z ∈ latW Y v, N *ᵥ z ∈ latW Y v)
    {z : Fin n → AE F E} (hz : z ∈ latHat Y) : N *ᵥ z ∈ latHat Y := by
  have := latW_le (h _ (idem_mem hz))
  rwa [Matrix.mulVec_smul, idem_smul (at_mulVec_left hN z)] at this
end GlobalTheory.ThK.Dbl.Inert

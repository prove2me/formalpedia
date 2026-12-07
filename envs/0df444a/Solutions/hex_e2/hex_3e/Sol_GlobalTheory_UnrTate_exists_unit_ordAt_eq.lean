-- Prove2me | solution 1 for GlobalTheory.UnrTate.exists_unit_ordAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:52.543661+00:00
-- url     : https://prove2.me/submissions/335a5683-0fca-417a-841b-dac69f2d4548

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_ae.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderExistsUnits
import Theorems.hex_6b.hex_18.Thm_GlobalTheory_UnrTate_exists_valuation_eq_exp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_bc.Thm_GlobalTheory_BaseIdeleTriv_mem_aboveF
import Theorems.hex_3c.hex_a1.Thm_GlobalTheory_EtaProduct_mem_aboveF
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_Mem_EtaExt_mem_aboveF
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_ToricDistribution_mem_aboveF
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_UnrTate_valAt_one_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate
namespace GlobalTheory.UnrTate
theorem _root_.solution :
    ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (k : HeightOneSpectrum (𝓞 E) → ℤ), ∃ x : (Fv F v ⊗[F] E)ˣ, ∀ w ∈ Formalism.L2.Host.aboveF (L := E) F v, GlobalTheory.UnrTate.ordAt v w x = k w := by
  intro F E _ _ _ _ _ v k
  obtain ⟨b, hb⟩ := exists_valuation_eq_exp (Formalism.L2.Host.aboveF (L := E) F v) k
  refine ⟨Units.map (Algebra.TensorProduct.includeRight : E →ₐ[F] Fv F v ⊗[F] E).toMonoidHom b, fun w hw => ?_⟩
  have h := valAt_one_tmul v w (GlobalTheory.LFun.mem_aboveF.1 hw) b
  have h' : Valued.v (algebraMap E (w.adicCompletion E) b) = w.valuation E (b : E) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (b : E)
  rw [valAt_eq_exp, h', hb w hw] at h
  exact neg_injective (WithZero.exp_injective h)
end GlobalTheory.UnrTate

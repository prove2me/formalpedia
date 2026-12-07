-- Prove2me | solution 1 for PositivityTheory.ThKW.AutEtaA.eta_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:58:43.299492+00:00
-- url     : https://prove2.me/submissions/f12e3f49-edef-4d8d-b98e-72beaa3c12eb

import Definitions.hex_29.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaB
import Definitions.hex_8f.hex_48.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaC
import Theorems.hex_78.hex_a3.Thm_PositivityTheory_ThKW_AutEtaA_piInf_rI
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_32.Thm_GlobalTheory_InertTrivial_proj_val
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open Formalism.IndefR.LiftF Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.AutEtaA
theorem _root_.solution {B : Base F E} {η : (AEF F E)ˣ →* Circle} (h3 : HasExp B.emb η (fun _ => 1)) (t : (AEF F E)ˣ) :
    (η (GlobalTheory.InertTrivial.proj (rI F E) rI_idem t) : ℂ) =
      ∏ w, piInf (B.emb w) (t : AEF F E) / (‖piInf (B.emb w) (t : AEF F E)‖ : ℂ) := by
  have hAt : At (evI F) (((GlobalTheory.InertTrivial.proj (rI F E) rI_idem t : (AEF F E)ˣ) : AEF F E) - 1) := by
    intro u hu
    have hu1 : u.1 = 0 := (RingEquiv.map_eq_zero_iff (InfiniteAdeleRing.ringEquiv_mixedSpace F)).1 hu
    have h0 : algebraMap (AF F) (AEF F E) u * rI F E = 0 := by
      rw [rI, ← map_mul, show u * pairA F 1 0 = 0 from Prod.ext (show u.1 * 1 = 0 by rw [hu1, zero_mul])
        (show u.2 * 0 = 0 from mul_zero _), map_zero]
    rw [GlobalTheory.InertTrivial.proj_val, Algebra.smul_def]
    linear_combination ((t : AEF F E) - 1) * h0
  rw [h3 _ hAt]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hpi : piInf (B.emb w) ((GlobalTheory.InertTrivial.proj (rI F E) rI_idem t : (AEF F E)ˣ) : AEF F E) =
      piInf (B.emb w) (t : AEF F E) := by
    rw [GlobalTheory.InertTrivial.proj_val, map_add, map_mul, map_sub, map_one, piInf_rI]
    ring
  rw [zpow_one, hpi]
end PositivityTheory.ThKW.AutEtaA

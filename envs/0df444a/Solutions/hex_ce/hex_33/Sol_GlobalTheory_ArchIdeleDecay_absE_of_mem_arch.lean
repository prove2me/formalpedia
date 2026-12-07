-- Prove2me | solution 1 for GlobalTheory.ArchIdeleDecay.absE_of_mem_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:25:46.744986+00:00
-- url     : https://prove2.me/submissions/fc9b7e9b-c37a-4e6d-9d55-2abbf04ec4fb

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleWithArchimedeanComponents
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_f4.hex_61.Thm_GlobalTheory_Doubling_absEw_eq_sq
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_34.hex_ae.Thm_GlobalTheory_ThK_at_evI_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchIdeleDecay
open MeasureTheory Measure Set
open scoped ENNReal
attribute [local instance] secondCountable_unitsC borel_unitsC
variable {ι : Type} [Fintype ι]
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ArchIdeleDecay
theorem _root_.solution {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w)
    {l : (AE F E)ˣ} (hl : l ∈ idelesAt E (evI F)) :
    (absE F E l : ℝ) = ∏ w, ‖piInf (τ w) l.1‖ ^ 2 := by
  have hfin : ∀ v, GlobalTheory.Doubling.unitFin F E v l = 1 := fun v => by
    have := (at_evI_iff.1 hl) v
    rw [map_sub, map_one, sub_eq_zero] at this
    exact Units.ext this
  rw [GlobalTheory.Doubling.absE_apply, finprod_eq_one_of_forall_eq_one (fun v => by rw [hfin v, map_one]), mul_one]
  push_cast
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [GlobalTheory.Doubling.absEw_eq_sq hcm (τ w)]
  push_cast
  rfl
end GlobalTheory.ArchIdeleDecay

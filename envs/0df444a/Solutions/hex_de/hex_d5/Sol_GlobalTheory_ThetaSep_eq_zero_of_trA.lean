-- Prove2me | solution 1 for GlobalTheory.ThetaSep.eq_zero_of_trA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:25:27.425671+00:00
-- url     : https://prove2.me/submissions/55123d2d-6e6f-4f63-bc1b-d4a780fe9b25

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
import Definitions.hex_17.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaSumsTranslatesVanish
import Theorems.hex_8a.hex_62.Thm_GlobalTheory_ThetaSep_trace_one_ne
import Theorems.hex_0e.hex_22.Thm_GlobalTheory_ThetaSep_trA_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThetaSep
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.ThetaSep
theorem _root_.solution {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ F) (d : F) (hd : ∀ k, trA F (d * b k) = 0) :
    d = 0 := by
  by_contra hne
  have hz : ∀ z : F, trA F (d * z) = 0 := by
    intro z
    rw [← b.sum_repr z, Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [mul_smul_comm, map_rat_smul, hd, smul_zero]
  have h1 := hz d⁻¹
  rw [mul_inv_cancel₀ hne, trA_apply, map_one] at h1
  exact trace_one_ne F h1
end GlobalTheory.ThetaSep

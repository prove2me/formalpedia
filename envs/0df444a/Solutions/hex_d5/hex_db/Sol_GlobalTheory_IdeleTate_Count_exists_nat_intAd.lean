-- Prove2me | solution 1 for GlobalTheory.IdeleTate.Count.exists_nat_intAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:12:14.87511+00:00
-- url     : https://prove2.me/submissions/1877c810-d329-4877-8055-540dd7173424

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
import Theorems.hex_b6.hex_40.Thm_GlobalTheory_IdeleTate_Count_mem_intAd
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_AdIdem_exists_nat_mul_integral
import Theorems.hex_74.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_nat_mul_integral
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_IntegralFinAdele_exists_nat_mul_integral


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
open GlobalTheory GlobalTheory.IdeleTate GlobalTheory.IdeleTate.Count
open GlobalTheory.Doubling GlobalTheory.IdeleDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IdeleTate.Count
theorem _root_.solution (a : AF F) : ∃ n : ℕ, 0 < n ∧ n • a ∈ intAd F := by
  obtain ⟨n, hn, h⟩ := GlobalTheory.IntegralFinAdele.exists_nat_mul_integral F a.2
  refine ⟨n, hn, mem_intAd.2 fun v => ?_⟩
  have := h v
  rw [← nsmul_eq_mul] at this
  exact this
end GlobalTheory.IdeleTate.Count

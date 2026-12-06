-- Prove2me | solution 2 for GlobalTheory.IdeleTate.Count.exists_common
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T03:16:12.76366+00:00
-- url     : https://prove2.me/submissions/326203c0-a3bf-40e0-8b96-3f3e448fe285

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
import Theorems.hex_1e.hex_85.Thm_GlobalTheory_ThetaLatIndex_exists_common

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
theorem solution {R ι : Type} [AddCommGroup R] [Finite ι] (S : AddSubgroup R) (x : ι → R)
    (h : ∀ i, ∃ n : ℕ, 0 < n ∧ n • x i ∈ S) : ∃ n : ℕ, 0 < n ∧ ∀ i, n • x i ∈ S := by
  haveI := Fintype.ofFinite ι
  choose f hfpos hfmem using h
  refine ⟨∏ i : ι, f i, Finset.prod_pos (fun i _ => hfpos i), fun i => ?_⟩
  rcases Finset.dvd_prod_of_mem f (Finset.mem_univ i) with ⟨k, hk⟩
  rw [hk, mul_nsmul]
  exact S.nsmul_mem (hfmem i) k

-- Prove2me | Theorems.hex_0a.hex_b1.Thm_GlobalTheory_DblSiegelInv_rho_add_diag
-- name    : GlobalTheory.DblSiegelInv.rho_add_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:04:07.767044+00:00
-- url     : https://prove2.me/theorems/0ab170e5-3d9e-5741-8f3f-5a8b55eee71e
-- title:
--   Dbl Siegel Inv: rho add diag
-- statement:
--   The Dbl Siegel Inv construction uses the rho add diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairEquivariance.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairEquivariance.lean#L40-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Definitions.hex_33.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairEquivariance
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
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
open GlobalTheory GlobalTheory.DblSiegelInv
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {c : S →ₐ[R] S}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {ξ : S} {JA : Matrix α α S} {JB : Matrix β β S} {κ : Type} [Fintype κ]

theorem GlobalTheory.DblSiegelInv.rho_add_diag [Invertible (2 : R)] {d : Darboux (symp (R := R) c ξ JA JB) κ}
    {dd : Darboux (symp (R := R) c ξ JA (dbl JB)) (κ ⊕ κ)}
    (hdd : IsDblCoord c ξ JA JB d dd) (ψ : AddChar R ℂ) (A A' : Matrix α β S) (φ : (κ ⊕ κ → R) → ℂ) :
    dd.rho ψ (A * (diagCols β : Matrix (β ⊕ β) β S)ᵀ + A' * (diagCols β : Matrix (β ⊕ β) β S)ᵀ) φ =
      dd.rho ψ (A * (diagCols β : Matrix (β ⊕ β) β S)ᵀ) (dd.rho ψ (A' * (diagCols β : Matrix (β ⊕ β) β S)ᵀ) φ) := by sorry

-- Prove2me | Theorems.hex_38.hex_d0.Thm_GlobalTheory_ThK_ZonePolynomials_unifPoly
-- name    : GlobalTheory.ThK.ZonePolynomials.unifPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:01:01.5683+00:00
-- url     : https://prove2.me/theorems/38d03903-1241-5a94-9547-014fea7732a1
-- title:
--   Zone Polynomials: unif Poly
-- statement:
--   The Zone Polynomials construction uses the unif Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralElementActsByScalar.lean#L30-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralElementActsByScalar.lean#L30-L104

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfThetaSub
import Definitions.hex_40.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabT
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftRealLineDerivativeStatement
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_21.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCountableRankStatement
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_37.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstOfPolConst
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitContinuousStatement
import Definitions.hex_a0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExistsStatement
import Definitions.hex_bb.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralIteratedRealDerivativesStatement
import Definitions.hex_0f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementActsByScalar
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open GlobalTheory.WeakHolFamily GlobalTheory.ThK.FiniteLevelDerivatives
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZonePolynomials
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.ThK.ZonePolynomials.unifPoly {ι : Type} (A : Submodule ℂ (ι → GAd σ J → ℂ)) (hsm : ∀ Ψ ∈ A, ∀ i, IsSm σ J (Ψ i))
    (hder : ∀ γ, IsRealLine σ J γ → ∀ Ψ ∈ A, (fun i => lineDer γ (Ψ i)) ∈ A) (K : Set (GAd σ J))
    (hK : ∀ k ∈ K, k ∈ infPts σ J) (hKA : ∀ k ∈ K, ∀ Ψ ∈ A, (fun i x => Ψ i (x * k)) ∈ A)
    (hr : Module.rank ℂ A ≤ Cardinal.aleph0)
    (hL : ∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ (ι → GAd σ J → ℂ)), StrictMono N →
      (∀ i, N i ≤ A ∧ (∀ γ, IsRealLine σ J γ → ∀ Ψ ∈ N i, (fun j => lineDer γ (Ψ j)) ∈ N i) ∧
        ∀ k ∈ K, ∀ Ψ ∈ N i, (fun j x => Ψ j (x * k)) ∈ N i) → m ≤ L)
    (z : List (ℝ → GAd σ J) →₀ ℂ) (hz : IsCentral σ J z) :
    ∃ p : Polynomial ℂ, p.Monic ∧ ∀ Ψ ∈ A, ∀ i,
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (dop z)^[j] (Ψ i) = 0 := by sorry

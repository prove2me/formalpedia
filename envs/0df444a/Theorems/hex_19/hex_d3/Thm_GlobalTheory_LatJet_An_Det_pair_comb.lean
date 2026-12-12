-- Prove2me | Theorems.hex_19.hex_d3.Thm_GlobalTheory_LatJet_An_Det_pair_comb
-- name    : GlobalTheory.LatJet.An.Det.pair_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:14:28.984741+00:00
-- url     : https://prove2.me/theorems/19d35a6d-bd69-5994-baa1-7429aaa096d7
-- title:
--   Det: pair comb
-- statement:
--   The Det construction uses the pair comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetDeterminantOfDeRham.lean#L135-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetDeterminantOfDeRham.lean#L135-L158

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieImageCorrespondence
import Definitions.hex_f6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetGroupMorphismBaseChange
import Definitions.hex_f4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneOfSurjective
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_9d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetDeterminantOfDeRham
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.PeriodFamily
open GlobalTheory.LatJet GlobalTheory.LatJet.An
open scoped Classical Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An GlobalTheory.LatJet.An.Det

theorem GlobalTheory.LatJet.An.Det.pair_comb {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) {M : Type 1} [AddCommGroup M] [Module ℂ M] (P : Λ → M)
    (ψ : LinearMap.BilinForm ℂ M) (h : Fin g → ℝ) (k : ℂ)
    (hψ : ∀ x x' : Λ, ψ (P x) (P x') = k * (((x : Fin g → ℂ) ⬝ᵥ
      (Matrix.diagonal fun a ↦ (h a : ℂ)).mulVec (star (x' : Fin g → ℂ))).im : ℂ)) (c d : Λ →₀ ℂ) :
    ψ (Finsupp.linearCombination ℂ P c) (Finsupp.linearCombination ℂ P d) =
      k / (2 * Complex.I) * ∑ a, h a * (hol Λ c a * ahol Λ d a - ahol Λ c a * hol Λ d a) := by sorry

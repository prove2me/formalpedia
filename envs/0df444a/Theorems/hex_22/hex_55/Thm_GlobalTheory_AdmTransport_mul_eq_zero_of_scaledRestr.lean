-- Prove2me | Theorems.hex_22.hex_55.Thm_GlobalTheory_AdmTransport_mul_eq_zero_of_scaledRestr
-- name    : GlobalTheory.AdmTransport.mul_eq_zero_of_scaledRestr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:39:53.250497+00:00
-- url     : https://prove2.me/theorems/2255f12e-a7b1-5253-b271-04874a5de7e2
-- title:
--   Adm Transport: mul eq zero of scaled Restr
-- statement:
--   The Adm Transport construction uses the mul eq zero of scaled Restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexMultiplicationDeRhamForm.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexMultiplicationDeRhamForm.lean#L53-L59

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_d9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexMultiplicationDeRhamForm
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmTransport
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConductorValuations (inK IsScaledRestr)
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
variable {H : Type} [AddCommGroup H] [Module R H]

theorem GlobalTheory.AdmTransport.mul_eq_zero_of_scaledRestr (hinj : Function.Injective (inK (O := R) K H)) {D : R}
    {N N' : Module.End K (K ⊗[R] H)} {M M' : Module.End R H} (hM : IsScaledRestr D N M) (hM' : IsScaledRestr D N' M')
    (h0 : N * N' = 0) : M * M' = 0 := by sorry

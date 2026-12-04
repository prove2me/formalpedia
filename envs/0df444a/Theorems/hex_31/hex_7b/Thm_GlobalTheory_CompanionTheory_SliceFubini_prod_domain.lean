-- Prove2me | Theorems.hex_31.hex_7b.Thm_GlobalTheory_CompanionTheory_SliceFubini_prod_domain
-- name    : GlobalTheory.CompanionTheory.SliceFubini.prod_domain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:55:39.819917+00:00
-- url     : https://prove2.me/theorems/317bc1df-e31f-55f1-b4e8-95a046fe1a97
-- title:
--   Slice Fubini: prod domain
-- statement:
--   The Slice Fubini construction uses the prod domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuotNormaliserIndicator.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuotNormaliserIndicator.lean#L85-L96

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Definitions.hex_d7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsQuotNormaliserIndicator
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SliceFubini
variable {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [T2Space G₁]
  [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [T2Space G₂]
  [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]

theorem GlobalTheory.CompanionTheory.SliceFubini.prod_domain {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {D₁ : Set G₁} {D₂ : Set G₂}
    (h₁ : ∀ g : G₁, ∃! h : H₁, (h : G₁) * g ∈ D₁) (h₂ : ∀ g : G₂, ∃! h : H₂, (h : G₂) * g ∈ D₂)
    (g : G₁ × G₂) : ∃! h : H₁.prod H₂, (h : G₁ × G₂) * g ∈ D₁ ×ˢ D₂ := by sorry

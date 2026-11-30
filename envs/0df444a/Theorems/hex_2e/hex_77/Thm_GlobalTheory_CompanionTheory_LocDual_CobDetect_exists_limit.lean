-- Prove2me | Theorems.hex_2e.hex_77.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_exists_limit
-- name    : GlobalTheory.CompanionTheory.LocDual.CobDetect.exists_limit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:19:34.74413+00:00
-- url     : https://prove2.me/theorems/2e777588-36a9-46ce-977f-1153ecfa5ba1
-- title:
--   Cob Detect: exists limit
-- statement:
--   The Cob Detect construction uses the exists limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsLimitOfCauchyAdicFiltration.lean#L89-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsLimitOfCauchyAdicFiltration.lean#L89-L119

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_64.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMore
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.CobDetect
variable {G : Type} [Group G] [TopologicalSpace G] {LL : Type} [Field LL] {O : Type} [CommRing O]
    [Algebra O LL] {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    {ρ : Representation LL G V} (L : WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (ϖ : O)

theorem GlobalTheory.CompanionTheory.LocDual.CobDetect.exists_limit (w : G × G → ↥L.T)
    (hfin : ∀ n, Finite ↥(quotientCocycles L (pw L ϖ n) (stable_pw L ϖ n)))
    (hne : ∀ n, ∃ c, Sol L ϖ w n c)
    (hC : ∀ a : ℕ → ↥L.T, (∀ n, a (n + 1) - a n ∈ pw L ϖ n) → ∃ b, ∀ n, b - a n ∈ pw L ϖ n)
    (hS : ∀ x : ↥L.T, (∀ n, x ∈ pw L ϖ n) → x = 0) :
    ∃ F : G → ↥L.T, (∀ n, IsLocallyConstant fun g => (Submodule.Quotient.mk (F g) : ↥L.T ⧸ pw L ϖ n)) ∧
      ∀ g h, actT L g (F h) - F (g * h) + F g = w (g, h) := by sorry

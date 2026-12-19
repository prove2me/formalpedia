-- Prove2me | Theorems.hex_40.hex_ff.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TDZ_isIrreducible_prod__6927d91d3977
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TDZ_isIrreducible_prod__6927d91d3977
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:16:40.874357+00:00
-- url     : https://prove2.me/theorems/40ff24af-9d2d-5f9a-91fb-5f9e3d368126
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TDZ is Irreducible prod  6927d91d3977: P2 M Global Theory Companion Theory Hypotheses  TDZ is Irreducible prod  6927d91d3977
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TDZ is Irreducible prod  6927d91d3977 construction uses the P2 M Global Theory Companion Theory Hypotheses  TDZ is Irreducible prod  6927d91d3977 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyDisjointProductIrreducibleOfPolynomialRin.lean#L122-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyDisjointProductIrreducibleOfPolynomialRin.lean#L122-L142

import Mathlib
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_69.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfClsGLEqSingle
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_1c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskyGrothendieckPolynomialRingOfSegments
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_9d.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyDisjointProductIrreducibleOfPolynomialRin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TDZ
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
open GlobalTheory.CompanionTheory.Hypotheses₂.TD
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TDZ_isIrreducible_prod__6927d91d3977 (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness)
    (hZ : ZelevinskyPolynomialRing) {r t : ℕ} (π₁ : Irr k r) (π₂ : Irr k t)
    {A₀ A₁ : Multiset (IrrGL k)} (H₁ : HasSupport π₁.π A₀) (H₂ : HasSupport π₂.π A₁)
    (hU : ∀ x ∈ A₀, ∀ y ∈ A₁, ∀ j : ℤ, |j| ≤ 1 → x ≠ y.nu (j : ℂ)) :
    (prod₂ π₁.π π₂.π).IsIrreducible := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TDZ».«isIrreducible_prod₂» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TDZ_isIrreducible_prod__6927d91d3977

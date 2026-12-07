-- Prove2me | Theorems.hex_02.hex_54.Thm_GlobalTheory_CompanionTheory_UnramifiedZeta_psi_trivial
-- name    : GlobalTheory.CompanionTheory.UnramifiedZeta.psi_trivial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:56.417609+00:00
-- url     : https://prove2.me/theorems/0254b6ba-f851-58b9-92bd-51ec2018e495
-- title:
--   Unramified Zeta: psi trivial
-- statement:
--   The Unramified Zeta construction uses the psi trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCpowLtOne.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCpowLtOne.lean#L27-L39

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_31.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNegStatement
import Definitions.hex_21.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL3DiagStatement
import Definitions.hex_3f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL3LongWeylDualStatement
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL2DiagStatement
import Definitions.hex_fb.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL2LongWeylDualStatement
import Definitions.hex_11.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CauchyIdentitySchurGL3GL2Statement
import Definitions.hex_1c.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergEqLFactorStatement
import Definitions.hex_3f.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCpowLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramifiedZeta

theorem GlobalTheory.CompanionTheory.UnramifiedZeta.psi_trivial (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ψ : AddChar F Circle) (hψ : IsStd ψ) :
    (∀ x ∈ 𝒪[F], (Circle.coeHom.compAddChar ψ) x = 1) ∧
      (∀ x ∈ 𝒪[F], (Circle.coeHom.compAddChar ψ⁻¹) x = 1) := by sorry

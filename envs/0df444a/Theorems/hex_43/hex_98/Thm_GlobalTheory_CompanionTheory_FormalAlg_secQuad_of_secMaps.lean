-- Prove2me | Theorems.hex_43.hex_98.Thm_GlobalTheory_CompanionTheory_FormalAlg_secQuad_of_secMaps
-- name    : GlobalTheory.CompanionTheory.FormalAlg.secQuad_of_secMaps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:10:08.721971+00:00
-- url     : https://prove2.me/theorems/4398deaf-4db0-575f-9865-457152ad466b
-- title:
--   Formal Alg: sec Quad of sec Maps
-- statement:
--   The Formal Alg construction uses the sec Quad of sec Maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L81-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L81-L103

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg

theorem GlobalTheory.CompanionTheory.FormalAlg.secQuad_of_secMaps {X : Scheme.{0}} {A B : LB X} (hB : B.IsLB) (w : LB.Iso A B) {a₁ a₂ a₃ a₄ : A.Sec}
    {b₁ b₂ b₃ b₄ : B.Sec} (h₁ : SecMaps w a₁ b₁) (h₂ : SecMaps w a₂ b₂) (h₃ : SecMaps w a₃ b₃)
    (h₄ : SecMaps w a₄ b₄) (h : ∀ c, b₁.f c * b₂.f c = b₃.f c * b₄.f c) (c : A.ι) :
    a₁.f c * a₂.f c = a₃.f c * a₄.f c := by sorry

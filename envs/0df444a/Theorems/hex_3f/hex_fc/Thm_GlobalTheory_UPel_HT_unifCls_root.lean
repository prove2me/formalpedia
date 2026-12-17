-- Prove2me | Theorems.hex_3f.hex_fc.Thm_GlobalTheory_UPel_HT_unifCls_root
-- name    : GlobalTheory.UPel.HT.unifCls_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:59:42.254486+00:00
-- url     : https://prove2.me/theorems/3ffc6cc9-a012-5c41-8462-f69ef99e50cb
-- title:
--   HT: unif Cls root
-- statement:
--   The HT construction uses the unif Cls root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedComplexFibreMarkedLatticeClass.lean#L140-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedComplexFibreMarkedLatticeClass.lean#L140-L148

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT

theorem GlobalTheory.UPel.HT.unifCls_root {n : ℕ} (hn : 0 < n) (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ n) :
    ∃ v : ℤ, IsCoprime v n ∧ (ζ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (v : ℂ) / n) := by sorry

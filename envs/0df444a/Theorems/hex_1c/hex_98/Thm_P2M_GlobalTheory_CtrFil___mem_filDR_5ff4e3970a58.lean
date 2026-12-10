-- Prove2me | Theorems.hex_1c.hex_98.Thm_P2M_GlobalTheory_CtrFil___mem_filDR_5ff4e3970a58
-- name    : P2M_GlobalTheory_CtrFil___mem_filDR_5ff4e3970a58
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:26:04.348566+00:00
-- url     : https://prove2.me/theorems/1c9863c2-d1e9-5770-89b6-5f925740cea2
-- title:
--   P2 M Global Theory Ctr Fil   mem fil DR 5ff4e3970a58: P2 M Global Theory Ctr Fil   mem fil DR 5ff4e3970a58
-- statement:
--   The P2 M Global Theory Ctr Fil   mem fil DR 5ff4e3970a58 construction uses the P2 M Global Theory Ctr Fil   mem fil DR 5ff4e3970a58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L93-L102

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.CtrFil
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {J : Ideal B} (δ : DividedPowers J)
  (v : Derivation R B B)

theorem P2M_GlobalTheory_CtrFil___mem_filDR_5ff4e3970a58 (n : ℕ) {ω : Ω[B⁄R]} (hω : ω ∈ fil δ n • (⊤ : Submodule B Ω[B⁄R]) ⊔ N1 R δ) :
    ι1 ω ∈ filDR R δ n := by sorry

alias «GlobalTheory».«CtrFil».«ι_mem_filDR» := P2M_GlobalTheory_CtrFil___mem_filDR_5ff4e3970a58

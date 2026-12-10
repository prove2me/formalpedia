-- Prove2me | Theorems.hex_32.hex_73.Thm_P2M_GlobalTheory_CtrFil_ctr____c220ca1a83d4
-- name    : P2M_GlobalTheory_CtrFil_ctr____c220ca1a83d4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:17:38.498537+00:00
-- url     : https://prove2.me/theorems/3273068b-7153-5f1c-ab8c-b11df6c6f01e
-- title:
--   P2 M Global Theory Ctr Fil ctr    c220ca1a83d4: P2 M Global Theory Ctr Fil ctr    c220ca1a83d4
-- statement:
--   The P2 M Global Theory Ctr Fil ctr    c220ca1a83d4 construction uses the P2 M Global Theory Ctr Fil ctr    c220ca1a83d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L18-L20

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem P2M_GlobalTheory_CtrFil_ctr____c220ca1a83d4 (v : Derivation R B B) (ω : Ω[B⁄R]) :
    ctr v (ι1 ω) = algebraMap B (DR R B) (v.liftKaehlerDifferential ω) := by sorry

alias «GlobalTheory».«CtrFil».«ctr_ι'» := P2M_GlobalTheory_CtrFil_ctr____c220ca1a83d4

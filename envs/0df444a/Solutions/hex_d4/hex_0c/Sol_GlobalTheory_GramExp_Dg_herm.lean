-- Prove2me | solution 1 for GlobalTheory.GramExp.Dg_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:30:00.171221+00:00
-- url     : https://prove2.me/submissions/4b4f0471-bc69-4ca9-a835-f8da82a2c05a

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetImageBall
import Theorems.hex_12.hex_ec.Thm_GlobalTheory_GramExp_sgn_append
import Theorems.hex_a8.hex_cc.Thm_GlobalTheory_GramExp_diag_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SnMass
open scoped ENNReal
open GlobalTheory GlobalTheory.GramExp
namespace GlobalTheory.GramExp
theorem _root_.solution {a : ℕ} {d : Fin a → ℂ} (hd : Sgn d) (m : ℕ) : (Dg d m)ᴴ = Dg d m := diag_herm (sgn_append hd m)
end GlobalTheory.GramExp

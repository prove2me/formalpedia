-- Prove2me | Theorems.hex_02.hex_de.Thm_GlobalTheory_UPel_HT_unifCls_unit_iff
-- name    : GlobalTheory.UPel.HT.unifCls_unit_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:55:25.868575+00:00
-- url     : https://prove2.me/theorems/02de0357-aff1-5d49-bc3d-b3e12423e2f2
-- title:
--   HT: unif Cls unit iff
-- statement:
--   The HT construction uses the unif Cls unit iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedComplexFibreMarkedLatticeClass.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedComplexFibreMarkedLatticeClass.lean#L34-L44

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
variable {g : ℕ} {Q : Type} [CommGroup Q] {L : Type} [AddCommGroup L]
  (e : (Fin g → ℂ) → Q) (P : L →+ (Fin g → ℂ))

theorem GlobalTheory.UPel.HT.unifCls_unit_iff (hker : ∀ z, e z = 1 ↔ z ∈ P.range) (hinj : Function.Injective P) {n : ℕ}
    (hn : 0 < n) (v : L) : e ((n : ℂ)⁻¹ • P v) = 1 ↔ ∃ w, v = n • w := by sorry

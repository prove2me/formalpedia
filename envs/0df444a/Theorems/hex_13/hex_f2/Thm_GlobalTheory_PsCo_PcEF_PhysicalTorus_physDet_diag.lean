-- Prove2me | Theorems.hex_13.hex_f2.Thm_GlobalTheory_PsCo_PcEF_PhysicalTorus_physDet_diag
-- name    : GlobalTheory.PsCo.PcEF.PhysicalTorus.physDet_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:28.010091+00:00
-- url     : https://prove2.me/theorems/13f27001-a752-51c2-91f8-ebf15da1cbb7
-- title:
--   Physical Torus: phys Det diag
-- statement:
--   The Physical Torus construction uses the phys Det diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetOnCompactTorus.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetOnCompactTorus.lean#L23-L34

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_e5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.PhysicalTorus
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.PhysicalTorus.physDet_diag (ε : Fin n → Bool) (s : Fin n → ℂ) :
    physDet ε (Matrix.diagonal s) = ∏ x : {x : Fin n × Fin n // IsPhys ε x}, (1 - s x.1.1 * star (s x.1.2)) := by sorry

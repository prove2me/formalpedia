-- Prove2me | Theorems.hex_31.hex_8a.Thm_GlobalTheory_ConeSq_smul_mem
-- name    : GlobalTheory.ConeSq.smul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:56:01.45036+00:00
-- url     : https://prove2.me/theorems/318a69e1-aa6e-5261-b8f7-fa492d14deae
-- title:
--   Cone Sq: smul mem
-- statement:
--   The Cone Sq construction uses the smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetSquaresConeOfCompactPosDef.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetSquaresConeOfCompactPosDef.lean#L29-L32

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_55.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefQuadMargin
import Definitions.hex_dc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetSquaresConeOfCompactPosDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.ConeSq
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ConeSq.smul_mem {S : Finset (ι → ℤ)} {P : Matrix ι ι ℝ} {a : ℝ} (ha : 0 ≤ a) (hP : P ∈ cone S) :
    a • P ∈ cone S := by sorry

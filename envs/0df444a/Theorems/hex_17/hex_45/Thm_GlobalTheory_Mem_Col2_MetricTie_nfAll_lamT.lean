-- Prove2me | Theorems.hex_17.hex_45.Thm_GlobalTheory_Mem_Col2_MetricTie_nfAll_lamT
-- name    : GlobalTheory.Mem.Col2.MetricTie.nfAll_lamT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:40:19.299644+00:00
-- url     : https://prove2.me/theorems/1745cf74-4ebf-5822-8909-5973d67d382f
-- title:
--   Metric Tie: nf All lam T
-- statement:
--   The Metric Tie construction uses the nf All lam T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOfIsON.lean#L184-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOfIsON.lean#L184-L186

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
import Definitions.hex_39.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MetricTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.DivisionValues Matrix
open scoped ComplexOrder

theorem GlobalTheory.Mem.Col2.MetricTie.nfAll_lamT {R : Ranks} {ι : Type} [Fintype ι] (hc : ι → HCParam R) (j : ℕ) :
    nfAll (GlobalTheory.Mem.Col2.lamT hc j) = nfAll fun τ => Examples₂.lamOf (hc τ) j := by sorry

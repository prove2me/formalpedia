-- Prove2me | Theorems.hex_0b.hex_80.Thm_GlobalTheory_TilClass_exists_ext_frame
-- name    : GlobalTheory.TilClass.exists_ext_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:43:30.555408+00:00
-- url     : https://prove2.me/theorems/0b8022e1-830b-5830-b9e0-9b7139e4d0fe
-- title:
--   Til Class: exists ext frame
-- statement:
--   The Til Class construction uses the exists ext frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TilLatticesOfLevel.lean#L70-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TilLatticesOfLevel.lean#L70-L86

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TilClass
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.TopStep (sumE prH extI redGL)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable (hconj : ∀ (τ : E →+* ℂ) (a : E), τ (star a) = starRingEnd ℂ (τ a))
  (hbig : 2 ^ Module.finrank ℚ E < ∏ P ∈ ST, Ideal.absNorm P.asIdeal) {pi : 𝓞 E}
  (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
include hconj hbig hT hG

theorem GlobalTheory.TilClass.exists_ext_frame (hQ : ∀ P : Q, pi ∉ P.1.asIdeal) (a : UF E N × GLG E N SG × GLQ E N Q) (p q : DecoF E n ∅ SG Q)
    (H : a • tilFr (ST := ST) hN pi p = tilFr (ST := ST) hN pi q) :
    ∃ g : UF E n × GLG E n SG × GLQ E n Q, a = (extUH hN g.1, extGH hN g.2.1, extQ E hN Q g.2.2) ∧ g • p = q := by sorry

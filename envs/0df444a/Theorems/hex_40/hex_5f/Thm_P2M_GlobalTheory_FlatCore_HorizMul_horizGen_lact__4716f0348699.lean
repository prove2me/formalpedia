-- Prove2me | Theorems.hex_40.hex_5f.Thm_P2M_GlobalTheory_FlatCore_HorizMul_horizGen_lact__4716f0348699
-- name    : P2M_GlobalTheory_FlatCore_HorizMul_horizGen_lact__4716f0348699
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:47:51.301877+00:00
-- url     : https://prove2.me/theorems/405f8b20-433a-58ad-80c1-ad394f9d15d1
-- title:
--   P2 M Global Theory Flat Core Horiz Mul horiz Gen lact  4716f0348699: P2 M Global Theory Flat Core Horiz Mul horiz Gen lact  4716f0348699
-- statement:
--   The P2 M Global Theory Flat Core Horiz Mul horiz Gen lact  4716f0348699 construction uses the P2 M Global Theory Flat Core Horiz Mul horiz Gen lact  4716f0348699 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizGenZpowMulMemSS.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizGenZpowMulMemSS.lean#L41-L45

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_fa.hex_13.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecMulAndConstTermMul
import Definitions.hex_33.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizGenZpowMulMemSS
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
open GlobalTheory GlobalTheory.FlatCore GlobalTheory.FlatCore.HorizMul
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_GlobalTheory_FlatCore_HorizMul_horizGen_lact__4716f0348699 {Ψ : Finset (E →+* ℂ)} (τ : Ψ) (γ : GL (Fin r) E) (x : Frame Ψ r) :
    horizGen τ (lact γ x) = (τ.1 γ.1.det)⁻¹ * horizGen τ x := by sorry

alias «GlobalTheory».«FlatCore».«HorizMul».«horizGen_lact'» := P2M_GlobalTheory_FlatCore_HorizMul_horizGen_lact__4716f0348699

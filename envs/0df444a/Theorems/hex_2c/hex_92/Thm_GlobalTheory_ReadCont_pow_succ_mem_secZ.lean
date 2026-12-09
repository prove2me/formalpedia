-- Prove2me | Theorems.hex_2c.hex_92.Thm_GlobalTheory_ReadCont_pow_succ_mem_secZ
-- name    : GlobalTheory.ReadCont.pow_succ_mem_secZ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T17:44:46.406763+00:00
-- url     : https://prove2.me/theorems/2c92bb69-77d9-5dfd-ae8f-7ed894fcd8cd
-- title:
--   Read Cont: pow succ mem sec Z
-- statement:
--   The Read Cont construction uses the pow succ mem sec Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnReadingIntegerExponentSection.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnReadingIntegerExponentSection.lean#L18-L24

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOnRdUFlat
import Definitions.hex_5e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlagStatement
import Definitions.hex_f1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnReadingIntegerExponentSection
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
open GlobalTheory GlobalTheory.ReadCont
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.ReadCont.pow_succ_mem_secZ {e : Ix Dw → ℤ} {g : Rul Xo c} (hg : g ∈ secZ Xo c e) (m : ℕ) :
    g ^ (m + 1) ∈ secZ Xo c ((m + 1) • e) := by sorry

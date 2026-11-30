-- Prove2me | Theorems.hex_1e.hex_8d.Thm_GlobalTheory_PrimePart_frobOnType
-- name    : GlobalTheory.PrimePart.frobOnType
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:23.745543+00:00
-- url     : https://prove2.me/theorems/1e8d29e2-a58b-5f4f-8b89-87ab3f45c900
-- title:
--   Prime Part: frob On Type
-- statement:
--   The Prime Part construction uses the frob On Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusActsOnTypeAtValuation.lean#L107-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusActsOnTypeAtValuation.lean#L107-L147

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_cd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusActsOnTypeAtValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimePart
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth
  GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}
variable {c : Coeff l} {T : CDVR} (io : c.F →+* T.Fr) {p : ℕ} [Fact p.Prime] (X : ValExt T p)

theorem GlobalTheory.PrimePart.frobOnType : FrobOnType io X := by sorry

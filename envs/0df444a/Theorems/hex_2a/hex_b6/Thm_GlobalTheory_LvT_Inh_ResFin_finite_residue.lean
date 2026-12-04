-- Prove2me | Theorems.hex_2a.hex_b6.Thm_GlobalTheory_LvT_Inh_ResFin_finite_residue
-- name    : GlobalTheory.LvT.Inh.ResFin.finite_residue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:04.987768+00:00
-- url     : https://prove2.me/theorems/2ab6817d-cf5e-59f2-967b-e65491038e81
-- title:
--   Res Fin: finite residue
-- statement:
--   The Res Fin construction uses the finite residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ResiduallyFiniteUnitOff.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ResiduallyFiniteUnitOff.lean#L24-L42

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_20.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ResiduallyFiniteUnitOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
open Formalism.L2.Col (conjPrime₂ PosStar hStd UF Sp)
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Inh GlobalTheory.LvT.Inh.ResFin

theorem GlobalTheory.LvT.Inh.ResFin.finite_residue {K : Type} [Field K] [NumberField K] (Q : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (Q.valuation K).valuationSubring) := by sorry

-- Prove2me | Theorems.hex_2e.hex_e8.Thm_GlobalTheory_NormSum_PartSupp_zeroAt_mul_left
-- name    : GlobalTheory.NormSum.PartSupp.zeroAt_mul_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:02:08.095877+00:00
-- url     : https://prove2.me/theorems/2ee86378-7eed-5dcb-935b-37f5fb10d1ac
-- title:
--   Part Supp: zero At mul left
-- statement:
--   The Part Supp construction uses the zero At mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuppInertUnitaryAdelicPointComponentAtPrimes.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuppInertUnitaryAdelicPointComponentAtPrimes.lean#L12-L16

import Mathlib
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_9e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuppInertUnitaryAdelicPointComponentAtPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.PartSupp
open Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum.VacInt

theorem GlobalTheory.NormSum.PartSupp.zeroAt_mul_left (D : Formalism.BasicNotions.D7) {q : ℕ} {e z : AE D} (he : e ∈ OhE D) (hz : ZeroAt D q z) :
    ZeroAt D q (e * z) := by sorry

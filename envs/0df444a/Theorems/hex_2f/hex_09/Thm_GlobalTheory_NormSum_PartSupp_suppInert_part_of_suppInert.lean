-- Prove2me | Theorems.hex_2f.hex_09.Thm_GlobalTheory_NormSum_PartSupp_suppInert_part_of_suppInert
-- name    : GlobalTheory.NormSum.PartSupp.suppInert_part_of_suppInert
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:56:21.606426+00:00
-- url     : https://prove2.me/theorems/2f09bd96-9d5f-5a10-ba18-e8b7eb908d23
-- title:
--   Part Supp: supp Inert part of supp Inert
-- statement:
--   The Part Supp construction uses the supp Inert part of supp Inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuppInertUnitaryAdelicPointComponentAtPrimes.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuppInertUnitaryAdelicPointComponentAtPrimes.lean#L27-L30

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

theorem GlobalTheory.NormSum.PartSupp.suppInert_part_of_suppInert : ∀ {D : Formalism.BasicNotions.D7} {N : ℕ} (P : ℕ → Prop) (y : Formalism.MainNotions.StandardLatticesGL3.GA D N),
    Formalism.MainNotions.StandardLatticesGL3.SuppInert D (y : GL (Fin N) (Formalism.MainNotions.StandardLatticesGL3.AE D)) →
      Formalism.MainNotions.StandardLatticesGL3.SuppInert D (GlobalTheory.NormSum.VacInt.part D P y : GL (Fin N) (Formalism.MainNotions.StandardLatticesGL3.AE D)) := by sorry

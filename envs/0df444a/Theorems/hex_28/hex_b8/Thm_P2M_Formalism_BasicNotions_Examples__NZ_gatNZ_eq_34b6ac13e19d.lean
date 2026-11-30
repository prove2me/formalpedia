-- Prove2me | Theorems.hex_28.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gatNZ_eq_34b6ac13e19d
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_gatNZ_eq_34b6ac13e19d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:53:11.671605+00:00
-- url     : https://prove2.me/theorems/28b89437-2796-52a4-87fb-8cf30f58955f
-- title:
--   P2 M Formalism Basic Notions Examples  NZ gat NZ eq 34b6ac13e19d: P2 M Formalism Basic Notions Examples  NZ gat NZ eq 34b6ac13e19d
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ gat NZ eq 34b6ac13e19d construction uses the P2 M Formalism Basic Notions Examples  NZ gat NZ eq 34b6ac13e19d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevM.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevM.lean#L40-L44

import Definitions.hex_3a.hex_f8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevL
import Definitions.hex_e6.hex_22.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColA
import Definitions.hex_b6.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField Formalism.MainNotions.Inhab
variable {R : Ranks} {H : Host R} {p : ℕ}

theorem P2M_Formalism_BasicNotions_Examples__NZ_gatNZ_eq_34b6ac13e19d (S : Served H p) (T : Set ↥(R.Psi)) (r : ℕ) (lam : ↥(R.Psi) → DomWeight (R.N 0))
    (comp : Type) [Fintype comp] [DecidableEq comp] (e : ℕ) :
    haveI : Fact p.Prime := ⟨S.prime⟩
    haveI := charZero_Kn S
    (gatNZ S T r lam comp e).M = (gatC (placesOf S T r lam) (p_ne_Kn S) comp).M := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«gatNZ_eq» := P2M_Formalism_BasicNotions_Examples__NZ_gatNZ_eq_34b6ac13e19d

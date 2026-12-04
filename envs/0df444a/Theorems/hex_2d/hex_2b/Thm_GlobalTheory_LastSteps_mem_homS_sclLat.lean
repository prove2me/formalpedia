-- Prove2me | Theorems.hex_2d.hex_2b.Thm_GlobalTheory_LastSteps_mem_homS_sclLat
-- name    : GlobalTheory.LastSteps.mem_homS_sclLat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:46:06.614485+00:00
-- url     : https://prove2.me/theorems/2d2b8821-0074-5c08-8505-14d707237a5e
-- title:
--   Last Steps: mem hom S scl Lat
-- statement:
--   The Last Steps construction uses the mem hom S scl Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L197-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L197-L221

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.LastSteps.mem_homS_sclLat {N' N : ℕ} {e' e : ℕ → ℤ} {x : HomE E N' N} :
    x ∈ homS (LocE.sclLat P (qOf P) N' e') (LocE.sclLat P (qOf P) N e) ↔
      ∀ (l : Fin N) (l' : Fin N'), IntAt P (x (Pi.single l' 1) l * (qOf P : E) ^ (e' l'.1 - e l.1)) := by sorry

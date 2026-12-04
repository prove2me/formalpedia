-- Prove2me | Theorems.hex_30.hex_61.Thm_GlobalTheory_LocOver_UnipOnto_pairing_isotropicSpan_lastVector
-- name    : GlobalTheory.LocOver.UnipOnto.pairing_isotropicSpan_lastVector
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:28:04.234417+00:00
-- url     : https://prove2.me/theorems/30610ede-0b83-5140-97c0-667de38aacdd
-- title:
--   Unip Onto: pairing isotropic Span last Vector
-- statement:
--   The Unip Onto construction uses the pairing isotropic Span last Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean#L172-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean#L172-L173

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {H} {r : ℕ} (Fr : FrameD H r)

theorem GlobalTheory.LocOver.UnipOnto.pairing_isotropicSpan_lastVector : ∀ w ∈ H.X Fr.f, H.h w (Fr.f (Fin.last r)) = 0 := by sorry

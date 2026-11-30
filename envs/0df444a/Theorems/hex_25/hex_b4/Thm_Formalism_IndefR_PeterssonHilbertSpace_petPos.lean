-- Prove2me | Theorems.hex_25.hex_b4.Thm_Formalism_IndefR_PeterssonHilbertSpace_petPos
-- name    : Formalism.IndefR.PeterssonHilbertSpace.petPos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:06:00.724077+00:00
-- url     : https://prove2.me/theorems/25b4a7f3-8e8f-5ba2-b137-5205f4e92af9
-- title:
--   Petersson Hilbert Space: pet Pos
-- statement:
--   The Petersson Hilbert Space construction uses the pet Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MeasurableMulGA.lean#L24-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MeasurableMulGA.lean#L24-L64

import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_7c.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_MeasurableMulGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.PeterssonHilbertSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.PeterssonHilbertSpace.petPos (V : HSp D) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (hH : μ.IsHaarMeasure)
    (hF : IsFundamentalDomain (GQ V) 𝓕 μ) : PetPos V μ 𝓕 := by sorry

-- Prove2me | Theorems.hex_23.hex_1d.Thm_Formalism_IndefR_Links_hermPos_mono
-- name    : Formalism.IndefR.Links.hermPos_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:42.188602+00:00
-- url     : https://prove2.me/theorems/231dce85-ddc8-5efc-bfc7-1a520e530e36
-- title:
--   Links: herm Pos mono
-- statement:
--   The Links construction uses the herm Pos mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean#L22-L28

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.PeterssonHilbertSpace
variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem Formalism.IndefR.Links.hermPos_mono {C C' : Submodule ℂ X} {ip : X → X → ℂ} (h : IsHermPos C ip) (hle : C' ≤ C) :
    IsHermPos C' ip := by sorry

-- Prove2me | Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown.IsVacuum.mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:32:35.140058+00:00
-- url     : https://prove2.me/theorems/210d2033-1730-5a8c-b749-dc6d067f17fe
-- title:
--   Is Vacuum: mono
-- statement:
--   The Is Vacuum construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ShiftMapsUpDown.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/ShiftMapsUpDown.lean#L130-L132

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ShiftMapsUpDown
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown.IsVacuum.mono (Wl : WeilTied D X T) (V W : HSp D) {S S' : Finset (HeightOneSpectrum (𝓞 D.host.F))} (hS : S ⊆ S')
    {Φ : X.Sch V W} (h : IsVacuum Wl V W S Φ) : IsVacuum Wl V W S' Φ := by sorry

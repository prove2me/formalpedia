-- Prove2me | Theorems.hex_2c.hex_ef.Thm_P2M_Formalism_L2_SG_Pf_LocJEq_locJ_map_eq__5f0f6bb15d6e
-- name    : P2M_Formalism_L2_SG_Pf_LocJEq_locJ_map_eq__5f0f6bb15d6e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:19:01.701499+00:00
-- url     : https://prove2.me/theorems/2cef72bd-4087-57a2-8cb4-7863d703185e
-- title:
--   P2 M Formalism L2 SG Pf Loc JEq loc J map eq  5f0f6bb15d6e: P2 M Formalism L2 SG Pf Loc JEq loc J map eq  5f0f6bb15d6e
-- statement:
--   The P2 M Formalism L2 SG Pf Loc JEq loc J map eq  5f0f6bb15d6e construction uses the P2 M Formalism L2 SG Pf Loc JEq loc J map eq  5f0f6bb15d6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocJEqMeas.lean#L159-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocJEqMeas.lean#L159-L164

import Mathlib
import Definitions.hex_69.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEq
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.RealObj
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocJEq
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
variable (hB : WuBessel C)

theorem P2M_Formalism_L2_SG_Pf_LocJEq_locJ_map_eq__5f0f6bb15d6e (u u' : D.what₂.Word) (τ : D.what₂.Tau) (γ : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))
    (ν : Measure (Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))) :
    (locS hB u u' τ).J (ν.map (Smap C τ γ)) (trG (C.Q τ) (C.Qi τ) γ) =
      ((((cOf hB u τ : ℝ) : ℂ))⁻¹ * sclOf hB u u' τ) •
        (haveI := FiniteDimensional.complete ℂ (X.Vloc u (vOf X τ)); Jv ν (X.Wloc u (vOf X τ)) (X.Wloc u' (vOf X τ)) γ) := by sorry

alias «Formalism».«L2».«SG».«Pf».«LocJEq».«locJ_map_eq'» := P2M_Formalism_L2_SG_Pf_LocJEq_locJ_map_eq__5f0f6bb15d6e

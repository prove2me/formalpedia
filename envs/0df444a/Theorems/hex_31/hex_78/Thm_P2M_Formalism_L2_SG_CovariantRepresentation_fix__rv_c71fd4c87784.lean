-- Prove2me | Theorems.hex_31.hex_78.Thm_P2M_Formalism_L2_SG_CovariantRepresentation_fix__rv_c71fd4c87784
-- name    : P2M_Formalism_L2_SG_CovariantRepresentation_fix__rv_c71fd4c87784
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:48:38.400751+00:00
-- url     : https://prove2.me/theorems/317818d5-2153-5dbf-9a53-3bd70ebe17ac
-- title:
--   P2 M Formalism L2 SG Covariant Representation fix  rv c71fd4c87784: P2 M Formalism L2 SG Covariant Representation fix  rv c71fd4c87784
-- statement:
--   The P2 M Formalism L2 SG Covariant Representation fix  rv c71fd4c87784 construction uses the P2 M Formalism L2 SG Covariant Representation fix  rv c71fd4c87784 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CovariantRepresentation.lean#L124-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CovariantRepresentation.lean#L124-L134

import Mathlib
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_67.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovariantRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.KappaOffDiagonal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.CovariantRepresentation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word} {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V}

theorem P2M_Formalism_L2_SG_CovariantRepresentation_fix__rv_c71fd4c87784 {q : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ'} {h : X.B.I.Ginf} (hh : h ∈ pointwiseStabilizerInfinite X q)
    {y : (VS D).V} (hy : q.1.2 y ∈ fixedSubspaceOfRepresentative X q) (v : InfinitePlace X.B.I.F) :
    uMat ((q.1.1.1⁻¹ * h * q.1.1.1) v) *ᵥ rv X.B.I v (X.crd y) = rv X.B.I v (X.crd y) := by sorry

alias «Formalism».«L2».«SG».«CovariantRepresentation».«fix'_rv» := P2M_Formalism_L2_SG_CovariantRepresentation_fix__rv_c71fd4c87784

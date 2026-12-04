-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FormTranspose.sinf_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:23:42.097625+00:00
-- url     : https://prove2.me/submissions/950975da-8870-4182-a8b4-196bfffc45ca

import Mathlib
import Definitions.hex_f8.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameNormal
import Definitions.hex_68.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormAll
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_ab.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPinG
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_7c.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormTransp
import Theorems.hex_08.hex_99.Thm_Formalism_L2_SG_Pf_FormTranspose_ninf_mul
import Theorems.hex_c9.hex_62.Thm_Formalism_L2_SG_Pf_FormTranspose_ninf_inv
import Theorems.hex_17.hex_2d.Thm_Formalism_L2_SG_Pf_Sinf_conj_ninf
import Theorems.hex_42.hex_c8.Thm_Formalism_L2_SG_Pf_Sinf_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.FormTranspose
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.FormTranspose
theorem _root_.solution (u : D.what₂.Word) {a : X.B.I.Ginf} (ha : a ∈ X.SinfU u) {n : X.B.I.Ginf} (hn : n ∈ X.NinfU u) :
    a * n * a⁻¹ ∈ X.NinfU u := by
  obtain ⟨h, hh, m, hm, rfl⟩ := Sinf.levi X u ha
  have e : h * m * n * (h * m)⁻¹ = h * (m * n * m⁻¹) * h⁻¹ := by group
  rw [e]
  exact Sinf.conj_ninf X u hh (ninf_mul X u (ninf_mul X u hm hn) (ninf_inv X u hm))
end Formalism.L2.SG.Pf.FormTranspose

-- Prove2me | solution 1 for Formalism.L2.SG.LoopTerm.stInf_conj_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:45:44.603766+00:00
-- url     : https://prove2.me/submissions/0a5cb69d-2541-4c3d-b3f9-a23605e221c1

import Mathlib
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Definitions.hex_f6.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOfInhab
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_5f.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WittExistsHolds
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_ab.hex_4d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPinG
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_9c.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormRepX
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Theorems.hex_24.hex_e4.Thm_Formalism_L2_SG_LoopTerm_sinf_norm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTieOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Set
variable {D : D7} {X : HidaSetting D} {Y : Full X}
namespace Formalism.L2.SG.LoopTerm
theorem _root_.solution {u u' : D.what₂.Word} {γ γw s s' : X.B.I.Ginf} (hs : s ∈ X.SinfU u) (hs' : s' ∈ X.SinfU u')
    (hf : γ = s * γw * s'⁻¹) {y : X.B.I.Ginf} (hy : y ∈ X.NinfU u ∧ γ⁻¹ * y * γ ∈ X.NinfU u') :
    s⁻¹ * y * s ∈ Formalism.L2.SG.RealObj.StInf X u u' γw := by
  obtain ⟨hy1, hy2⟩ := hy
  subst hf
  have hsi : s⁻¹ ∈ X.SinfU u := by
    first
      | exact (Formalism.L2.SG.Pf.SinfSub X.B.I X.eR (X.zR u)).inv_mem hs
      | exact (Formalism.L2.SG.Pf.SinfSub X.eR (X.zR u)).inv_mem hs
  have hs'i : s'⁻¹ ∈ X.SinfU u' := by
    first
      | exact (Formalism.L2.SG.Pf.SinfSub X.B.I X.eR (X.zR u')).inv_mem hs'
      | exact (Formalism.L2.SG.Pf.SinfSub X.eR (X.zR u')).inv_mem hs'
  show s⁻¹ * y * s ∈ X.NinfU u ∧ γw⁻¹ * (s⁻¹ * y * s) * γw ∈ X.NinfU u'
  refine ⟨?_, ?_⟩
  · have h1 := sinf_norm hsi hy1
    rwa [inv_inv] at h1
  · have h2 := sinf_norm hs'i hy2
    have h3 : γw⁻¹ * (s⁻¹ * y * s) * γw =
        s'⁻¹ * ((s * γw * s'⁻¹)⁻¹ * y * (s * γw * s'⁻¹)) * s'⁻¹⁻¹ := by
      group
    rw [h3]
    exact h2
end Formalism.L2.SG.LoopTerm

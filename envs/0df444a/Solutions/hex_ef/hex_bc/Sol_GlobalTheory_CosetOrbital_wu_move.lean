-- Prove2me | solution 1 for GlobalTheory.CosetOrbital.wu_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:08:42.814009+00:00
-- url     : https://prove2.me/submissions/c94a434c-d910-440d-b2b8-bf42932c651d

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_f8.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameNormal
import Definitions.hex_7c.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormTransp
import Definitions.hex_bd.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompL
import Definitions.hex_bb.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCharPfRat
import Definitions.hex_37.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LeadingMinors
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagTermInvariantsConstOnRationalDoubleCosetStatement
import Definitions.hex_92.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalIntegralsTermsOneDoubleCoset
import Theorems.hex_c9.hex_62.Thm_Formalism_L2_SG_Pf_FormTranspose_ninf_inv
import Theorems.hex_67.hex_a1.Thm_Formalism_L2_SG_RealObj_InfCut_piIso_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.CosetOrbital
open Formalism.L2.SG.Pf.FormTranspose
namespace GlobalTheory.CosetOrbital
theorem _root_.solution {D : D7} (X : HidaSetting D) (v : D.what₂.Word) (s : X.B.I.Ginf) (hs : s ∈ X.NinfU v) (h : X.B.I.Ginf)
    (hh : h ∈ X.SinfU v) (x : X.B.I.Ginf) :
    X.Wu v ((s⁻¹ * h) * x) = (X.psiInfU v s⁻¹ * X.psiInfU v h) •
      (Formalism.L2.SG.RealObj.InfCut.piIso X v h hh) (X.Wu v x) := by
  have hNS : ∀ {s : X.B.I.Ginf}, s ∈ X.NinfU v → s ∈ X.SinfU v := fun hs p => (hs p).1
  have hsi : s⁻¹ ∈ X.NinfU v := ninf_inv X v hs
  rw [mul_assoc, (X.Wu_spec v).1 s⁻¹ (hNS hsi) (h * x), (X.piU_rep v).2.2.2.1 s⁻¹ hsi,
    ContinuousLinearMap.one_apply, (X.Wu_spec v).1 h hh x, Formalism.L2.SG.RealObj.InfCut.piIso_apply, smul_smul]
  rfl
end GlobalTheory.CosetOrbital

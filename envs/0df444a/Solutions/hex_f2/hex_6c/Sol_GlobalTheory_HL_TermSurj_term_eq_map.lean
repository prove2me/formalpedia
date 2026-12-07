-- Prove2me | solution 1 for GlobalTheory.HL.TermSurj.term_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:41.645674+00:00
-- url     : https://prove2.me/submissions/68b63b1b-a0ac-45d8-9f0b-63806d9f2b16

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_50.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdmissibleIntegralFrameOfLocalTermsStatement
import Definitions.hex_3e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowEqIffMovedLatticeInnerDataEqStatement
import Definitions.hex_f5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinatesStatement
import Definitions.hex_ee.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsGlobalTermPhaseStatement
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_1e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalHermitianFramesRationalWitnessesPhaseStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_36.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDatumEquivariantFlagIsometries
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTermOfGlobalTermStrongApprox
import Theorems.hex_d4.hex_f2.Thm_GlobalTheory_HL_TermSurj_ext_mul
import Theorems.hex_a3.hex_92.Thm_GlobalTheory_HL_TermSurj_ext_inv
import Theorems.hex_a1.hex_7e.Thm_GlobalTheory_HL_TermSurj_eq_map_of_local
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1
import Theorems.hex_ab.hex_43.Thm_GlobalTheory_T_globalHermitianFrames_rational_witnesses_phase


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
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.TermSurj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
namespace GlobalTheory.HL.TermSurj
theorem _root_.solution {A : Places F E sig} {r k : ℕ} (G : GFrames A r k) (hk : 4 * r + 7 ≤ k) {d : G.Dat}
    {Λ Γ : G.Lt} (hΛ : G.IsTerm d Λ) (hΓ : G.IsTerm d Γ) :
    (∃ x ∈ G.N, Γ = Λ.map ((x : G.V →ₗ[E] G.V).restrictScalars (𝓞 E))) ∧
      ∃ x ∈ G.N', Γ = Λ.map ((x : G.V →ₗ[E] G.V).restrictScalars (𝓞 E)) := by
  obtain ⟨⟨n0, hn0, n0', hn0', h0⟩, -⟩ := GlobalTheory.T.globalHermitianFrames_rational_witnesses_phase A r k G hk d Λ hΛ
  obtain ⟨⟨n1, hn1, n1', hn1', h1⟩, -⟩ := GlobalTheory.T.globalHermitianFrames_rational_witnesses_phase A r k G hk d Γ hΓ
  refine ⟨⟨n1 * n0⁻¹, G.N.mul_mem hn1 (G.N.inv_mem hn0), eq_map_of_local A hΛ.1 hΓ.1 _ fun p => ?_⟩,
    ⟨n1' * n0'⁻¹, G.N'.mul_mem hn1' (G.N'.inv_mem hn0'), eq_map_of_local A hΛ.1 hΓ.1 _ fun p => ?_⟩⟩
  · obtain ⟨m0, -, e0⟩ := hn0 p
    obtain ⟨m0', -, e0'⟩ := hn0' p
    obtain ⟨m1, -, e1⟩ := hn1 p
    obtain ⟨m1', -, e1'⟩ := hn1' p
    obtain ⟨-, -, -, -, s0, -, -, -⟩ := h0 p m0 m0' e0 e0'
    obtain ⟨-, -, -, -, s1, -, -, -⟩ := h1 p m1 m1' e1 e1'
    refine ⟨m1 * m0⁻¹, ext_mul A e1 (ext_inv A e0), ?_⟩
    rw [s0, s1, smul_smul, inv_mul_cancel_right]
  · obtain ⟨m0, -, e0⟩ := hn0 p
    obtain ⟨m0', -, e0'⟩ := hn0' p
    obtain ⟨m1, -, e1⟩ := hn1 p
    obtain ⟨m1', -, e1'⟩ := hn1' p
    obtain ⟨-, -, -, -, -, s0, -, -⟩ := h0 p m0 m0' e0 e0'
    obtain ⟨-, -, -, -, -, s1, -, -⟩ := h1 p m1 m1' e1 e1'
    refine ⟨m1' * m0'⁻¹, ext_mul A e1' (ext_inv A e0'), ?_⟩
    rw [s0, s1, smul_smul, inv_mul_cancel_right]
end GlobalTheory.HL.TermSurj

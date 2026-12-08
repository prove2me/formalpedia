-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FourierN.exists_compact_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:34:29.356209+00:00
-- url     : https://prove2.me/submissions/7955b404-956d-4158-aae6-303a07faa548

import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_c9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalAdelicMatricesSelfAnnihilator
import Definitions.hex_62.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteAnnihilatorOpenSubgroupInBox
import Definitions.hex_8a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousTraceMul
import Definitions.hex_c0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionIsotropicRestrictionNeZero
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfCoefficientsSeparatingCharactersEqZero
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Theorems.hex_46.hex_1a.Thm_GlobalTheory_CompanionTheory_FourierN_isClosed_hermA
import Theorems.hex_ed.hex_7a.Thm_GlobalTheory_CompanionTheory_FourierN_adj_sym
import Theorems.hex_47.hex_b4.Thm_GlobalTheory_CompanionTheory_FourierN_sym_add
import Theorems.hex_2f.hex_d5.Thm_GlobalTheory_CompanionTheory_FourierN_sym_herm
import Theorems.hex_32.hex_19.Thm_GlobalTheory_CompanionTheory_FourierN_sym_rat
import Theorems.hex_2c.hex_98.Thm_GlobalTheory_CompanionTheory_FourierN_continuous_sym
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_TowerResNonzero_lattice_ratMx
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierN
variable {D : D7} {n : ℕ}
namespace GlobalTheory.CompanionTheory.FourierN
theorem _root_.solution : ∃ K : Set (hermA D n), IsCompact K ∧ ∀ x, ∃ γ ∈ ratHerm D n, γ + x ∈ K := by
  obtain ⟨-, -, -, -, -, K₀, hK₀, hcov⟩ := GlobalTheory.TowerResNonzero.lattice_ratMx D n n
  refine ⟨Subtype.val ⁻¹' (sym '' K₀),
    (isClosed_hermA (D := D) (n := n)).isClosedEmbedding_subtypeVal.isCompact_preimage (hK₀.image continuous_sym), fun x => ?_⟩
  obtain ⟨γ, ⟨η, hη⟩, hk⟩ := hcov x.1
  have hη' : γ = rat η := hη.symm
  refine ⟨⟨sym γ, adj_sym γ⟩, ?_, γ + x.1, hk, ?_⟩
  · show sym γ ∈ ratMx D n n
    rw [hη']
    exact sym_rat η
  · rw [sym_add, sym_herm (x := x.1) x.2]
    rfl
end GlobalTheory.CompanionTheory.FourierN

-- Prove2me | solution 2 for PositivityTheory.SphericalProduct.extremeU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:04:41.198054+00:00
-- url     : https://prove2.me/submissions/9f20bfdf-be1f-4cdd-8069-d56e9e18431e

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_33.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetEigenvectorExistsStatement
import Definitions.hex_f1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEquivariantFormStatement
import Definitions.hex_5c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFactsStatement
import Definitions.hex_9a.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryFrobeniusReciprocityStatement
import Definitions.hex_f4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySwapReductionStatement
import Definitions.hex_92.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryInverseReductionStatement
import Definitions.hex_de.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryChamberDecompositionStatement
import Definitions.hex_70.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryJacquetNonzeroStatement
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParameters
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
import Definitions.hex_a2.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_ExtremeU
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_91.hex_ee.Thm_GlobalTheory_T_unitary_chamber_decomposition
import Theorems.hex_91.hex_4e.Thm_GlobalTheory_T_unitary_character_facts
import Theorems.hex_35.hex_9d.Thm_GlobalTheory_T_unitary_equivariant_form
import Theorems.hex_97.hex_2a.Thm_GlobalTheory_T_unitary_frobenius_reciprocity
import Theorems.hex_0a.hex_fe.Thm_GlobalTheory_T_unitary_inverse_reduction
import Theorems.hex_a7.hex_a9.Thm_GlobalTheory_T_unitary_jacquet_eigenvector_exists
import Theorems.hex_c7.hex_a8.Thm_GlobalTheory_T_unitary_jacquet_nonzero
import Theorems.hex_8f.hex_d3.Thm_GlobalTheory_T_unitary_swap_reduction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun
open PositivityTheory PositivityTheory.SphericalProduct
namespace PositivityTheory.SphericalProduct
theorem _root_.solution : ExtremeU := by
  intro L _ _ _ ϖ σ q n V _ _ ρ α hU hA hI hS
  obtain ⟨y, hy, hy1⟩ := GlobalTheory.T.unitary_jacquet_nonzero L ϖ σ q n V ρ α hU hA hI hS
  obtain ⟨y', ξ, hy', heig, h1⟩ := GlobalTheory.T.unitary_jacquet_eigenvector_exists L ϖ σ q n V ρ hU hA y hy hy1
  obtain ⟨lam, hlam0, hne, hlam⟩ := GlobalTheory.T.unitary_equivariant_form L ϖ σ q n V ρ hU hA ξ y' hy' heig h1
  obtain ⟨β, hβ⟩ := GlobalTheory.T.unitary_character_facts L ϖ σ q n V ρ hU ξ y' hy' heig h1
  obtain ⟨hW, f, hf, hfe⟩ := GlobalTheory.T.unitary_frobenius_reciprocity L ϖ σ q n V ρ α hU hA hI hS β lam hlam0 hne
    (fun t ht v => by rw [← hβ t ht]; exact hlam t ht v)
  exact GlobalTheory.T.unitary_chamber_decomposition GlobalTheory.T.unitary_swap_reduction GlobalTheory.T.unitary_inverse_reduction L ϖ σ q n hU V ρ hA hI hS.1 α β hW f hf hfe
end PositivityTheory.SphericalProduct

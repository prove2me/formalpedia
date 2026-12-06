-- Prove2me | solution 1 for CompanionTheory.Groth.GrothendieckPhiBijection.cusp_vWord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:35:18.373942+00:00
-- url     : https://prove2.me/submissions/9f3f7eb6-c77b-4f6a-9ca5-13b9563dc346

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_34.hex_e5.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_BernsteinZelevinsky_TopAdm
import Definitions.hex_d8.hex_5c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CuspidalTwistInjectiveImports
import Definitions.hex_b5.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContragredientProductIrreducibleImports
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_65.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_WordOccursOfSubquotientImports
import Definitions.hex_6e.hex_99.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_PhiZAux
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_SmGL_Segment_isCusp_term


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.GrothendieckPhiBijection
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.Groth.GrothendieckPhiBijection
theorem _root_.solution (Δ : Segment k) (S : Finset (Fin Δ.len)) : ∀ w ∈ vWord Δ S, w.IsCusp := by
  intro w hw
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hw
  exact Δ.isCusp_term a
end CompanionTheory.Groth.GrothendieckPhiBijection

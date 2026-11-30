-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.PfHerm.Lmap_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:42:11.516124+00:00
-- url     : https://prove2.me/submissions/2da5a757-ed56-4f90-a5ee-6e590f0a66b7

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_e1.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatrixEulerProduct
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_psi_mem
import Theorems.hex_8e.hex_7c.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_coord_psi
import Theorems.hex_a8.hex_c1.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_psi_coord
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_mg_mem
import Theorems.hex_bb.hex_64.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_psi_map
import Theorems.hex_12.hex_e0.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_mg_map
import Theorems.hex_d1.hex_16.Thm_GlobalTheory_CompanionTheory_SW_PfHerm_Lmap_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5b.hex_e1.Thm_Formalism_HN_QuotientRealization_psi_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PfHerm
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R]
variable {d n : ℕ}
namespace GlobalTheory.CompanionTheory.SW.PfHerm
theorem _root_.solution [CharZero F] {σ : E →ₐ[F] E} (hinv : ∀ x, σ (σ x) = x)
    (h2 : Module.finrank F E = 2) {δ : E} (hδ : δ ≠ 0) (hσδ : σ δ = -δ)
    (b : Module.Basis (Fin d) F E) (g : Matrix (Fin n) (Fin n) E) (x : Idx n d → F) :
    Lmap R σ b g (fun i => algebraMap F R (x i)) = fun i => algebraMap F R (Lmap F σ b g x i) := by
  have hH := mg_mem F hinv (g.map (inclR F)) (psi_mem F hinv b x)
  have e1 := psi_coord F hinv h2 hδ hσδ b hH
  rw [Lmap_apply, ← psi_map, ← mg_map, ← e1, psi_map, coord_psi R h2]
  rfl
end GlobalTheory.CompanionTheory.SW.PfHerm

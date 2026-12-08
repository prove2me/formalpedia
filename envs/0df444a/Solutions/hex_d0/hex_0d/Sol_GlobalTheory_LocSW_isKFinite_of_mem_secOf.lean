-- Prove2me | solution 1 for GlobalTheory.LocSW.isKFinite_of_mem_secOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:41:50.516309+00:00
-- url     : https://prove2.me/submissions/161659b9-70ed-4b46-95cc-39fb671c1b75

import Mathlib
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Theorems.hex_69.hex_59.Thm_GlobalTheory_LocSW_coefMap_om
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory GlobalTheory.LocSW
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] [Invertible (2 : R)]
  (σ : E →ₐ[F] E) {n m : ℕ} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable {σ} {hQ : Q = StdUnn.blk4 0 1 (-1) 0} {C : TestClass R} {ψ : AddChar R ℂ} {JA : Matrix (Fin m) (Fin m) (R ⊗[F] E)}
  {χ : (R ⊗[F] E)ˣ →* Circle} {κ : Type} [Fintype κ] {d : LocDbx σ JA Q κ}
  {om : UG (conjR R σ) (JR R Q) →* Module.End ℂ ((κ → R) → ℂ)} {l : ((κ → R) → ℂ) →ₗ[ℂ] ℂ} {K : Subgroup (HA R σ Q)}
  {f : HA R σ Q → ℂ}
omit [Invertible (2 : R)]
namespace GlobalTheory.LocSW
theorem _root_.solution (h : f ∈ secOf σ hQ C om l K) : IsKFinite K f := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨W, _, hW⟩ := (kFin_iff _ K _).1 hφ.2
  exact isKFinite_iff.2 ⟨W.map (coefMap _ l), inferInstance, fun k hk => ⟨_, hW k hk, coefMap_om l φ k⟩⟩
end GlobalTheory.LocSW

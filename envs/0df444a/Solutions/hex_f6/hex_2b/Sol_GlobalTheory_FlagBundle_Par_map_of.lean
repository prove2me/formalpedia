-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Par.map_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:11.629488+00:00
-- url     : https://prove2.me/submissions/4919cc99-7c38-4df8-911e-bd69e158519a

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {k k' : ι → ℕ} {K K' : Type} [Field K] [Field K'] {O O' : Subring K} {g h : Mat m K}
namespace GlobalTheory.FlagBundle
namespace Par
theorem _root_.solution (hg : Par k O g) (v : K → K') (ψ : O →+* K') (hv : ∀ x : O, v x = ψ x) :
    Par k ⊤ (g.map v) := fun τ => by
  let A : Matrix (Fin (m τ)) (Fin (m τ)) O := fun i j => ⟨_, (hg τ).1 i j⟩
  have e1 : g τ = A.map O.subtype := rfl
  have e2 : g.map v τ = A.map ψ := by ext i j; exact hv (A i j)
  have e3 : (A.det : K) = (g τ).det := O.subtype.map_det A
  have e4 : A.det * ⟨_, (hg τ).2.2.1⟩ = 1 := Subtype.ext (by
    show (A.det : K) * (g τ).det⁻¹ = 1
    rw [e3]; exact mul_inv_cancel₀ (hg.det_ne τ))
  refine ⟨fun _ _ => trivial, ?_, trivial, fun i j hi hij => ?_⟩
  · rw [e2]
    show (ψ.mapMatrix A).det ≠ 0
    rw [← ψ.map_det]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ _).symm.trans (by rw [e4, map_one]))
  · show v (g τ i j) = 0
    rw [(hg τ).2.2.2 i j hi hij]
    exact (hv 0).trans (map_zero ψ)
end Par
end GlobalTheory.FlagBundle

-- Prove2me | solution 1 for GlobalTheory.SplitCoord.GramAt.gamS_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:57.214689+00:00
-- url     : https://prove2.me/submissions/cd832c37-1957-4de3-8a06-921ffb7db95c

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisGramLocalForm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GramAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {B : Base F E} {n m : ℕ} {W : Spc F E n} {W₁ : Spc F E m}
  {H : Plane E n m} {i₀ i₁ : ℕ} (hH : H.IsAdapted σ B W W₁ i₀ i₁) (hJ : ∀ i j, σ (W.J j i) = -W.J i j)
include hH
include hσ hJ
omit hσ hH hJ
namespace GlobalTheory.SplitCoord.GramAt
theorem _root_.solution {R S : Type} [Ring R] [Ring S] (f : R →+* S) {m : ℕ} (K : Matrix (Fin m) (Fin m) R) :
    ∀ a b : Ix m, gamS (K.map f) a b = f (gamS K a b)
  | ⟨0, _⟩, ⟨0, _⟩ => (map_zero f).symm
  | ⟨0, _⟩, ⟨1, _⟩ => (map_zero f).symm
  | ⟨0, _⟩, ⟨2, _⟩ => (map_one f).symm
  | ⟨1, _⟩, ⟨0, _⟩ => (map_zero f).symm
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ => (map_zero f).symm
  | ⟨2, _⟩, ⟨0, _⟩ => by show -1 = f (-1); rw [map_neg, map_one]
  | ⟨2, _⟩, ⟨1, _⟩ => (map_zero f).symm
  | ⟨2, _⟩, ⟨2, _⟩ => (map_zero f).symm
end GlobalTheory.SplitCoord.GramAt

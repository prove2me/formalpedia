-- Prove2me | solution 1 for GlobalTheory.ThK.AdaptEv.ext0_dotProduct_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:24:56.278092+00:00
-- url     : https://prove2.me/submissions/456a5c53-caf1-449a-990f-44eadbd9a534

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv

theorem solution {κ ι κ₁ R : Type} [Fintype κ] [Fintype ι] [Fintype κ₁] [CommRing R]
    (eq : κ ≃ ι ⊕ κ₁) (a : κ₁ → R) (b : κ → R) (hb : ∀ j, b (eq.symm (Sum.inr j)) = 0) : ext0 eq a ⬝ᵥ b = 0 := by
  simp only [dotProduct, ext0]
  rw [← Equiv.sum_comp eq.symm, Fintype.sum_sum_type]
  simp [hb]

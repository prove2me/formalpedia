-- Prove2me | Theorems.hex_36.hex_70.Thm_GlobalTheory_Vanishing_sum_mem_of_isPushout
-- name    : GlobalTheory.Vanishing.sum_mem_of_isPushout
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:28:40.098789+00:00
-- url     : https://prove2.me/theorems/36705b7f-1cb0-5f9c-b01a-8bd4b0282bdf
-- title:
--   Vanishing: sum mem of is Pushout
-- statement:
--   The Vanishing construction uses the sum mem of is Pushout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishesToPullChartIffOfFlat.lean#L143-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishesToPullChartIffOfFlat.lean#L143-L166

import Mathlib
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map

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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.Adelic (cutIdeal)
open H0
variable {k k' : Type} [CommRing k] [CommRing k'] {Y Y' T : Scheme.{0}} {φ : Y' ⟶ Y}
variable {p : Y ⟶ Sp k} {p' : Y' ⟶ Sp k'} {σ : k →+* k'} {B : LB Y} {B' : LB Y'} {O : Y.Opens}
  {I : Y.IdealSheafData} {I' : Y'.IdealSheafData} {n : ℕ}
  (hI : ∀ z, stalkId I' z = (stalkId I (φ z)).map (φ.stalkMap z).hom)

theorem GlobalTheory.Vanishing.sum_mem_of_isPushout [Algebra k k'] {A A' : Type} [CommRing A] [CommRing A'] (α : k →+* A)
    (β : k' →+* A') (ρ : A →+* A')
    (H : IsPushout (CommRingCat.ofHom α) (CommRingCat.ofHom (algebraMap k k')) (CommRingCat.ofHom ρ)
      (CommRingCat.ofHom β)) (J : Ideal A) (μ : k' →ₗ[k] k) {τ : Type*} (S : Finset τ) (c : τ → k')
    (x : τ → A) (h : ∑ t ∈ S, β (c t) * ρ (x t) ∈ J.map ρ) : ∑ t ∈ S, α (μ (c t)) * x t ∈ J := by sorry

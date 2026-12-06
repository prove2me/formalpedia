-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ref.unifAll_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:17:23.062631+00:00
-- url     : https://prove2.me/submissions/3f604295-7c65-49be-b0e0-cb467be1520d

import Mathlib
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_7b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFiniteExtAllModelsUniformised
import Definitions.hex_34.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TypingsAgree
import Definitions.hex_c3.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsIntIffOfNatural
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_75.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Ref_exists_isPhiAt
import Theorems.hex_33.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_Ref_nonempty_intData
import Theorems.hex_fa.hex_d9.Thm_GlobalTheory_IntegralPull_exists_finite_ext_all_models_uniformised
import Theorems.hex_bc.hex_05.Thm_GlobalTheory_IntegralPull_exists_index
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ref
open NumberField IsDedekindDomain IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
theorem solution : UnifAll Xo c := by
  intro la T io e ho y hy
  obtain ⟨T', φV, φ, -, z, hi, hl, hf, hc, -, -, hz, hm, hU⟩ :=
    GlobalTheory.IntegralPull.exists_finite_ext_all_models_uniformised Xo c T io y e la ho hy
  obtain ⟨r, hr, hv⟩ := GlobalTheory.IntegralPull.exists_index (V' := T'.V) φV φ (RingHom.congr_fun hc)
  obtain ⟨I⟩ := nonempty_intData z
  obtain ⟨P, hP⟩ := hU I
  obtain ⟨t, ht⟩ := exists_isPhiAt (ho.bc φ hr hv) z I P hP
  exact ⟨T', φV, φ, r, z, t, ⟨hi, hl, hf, hc, hr, hv⟩, hm, hz, ht⟩

-- Prove2me | Theorems.hex_1d.hex_ef.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocHf_locFE
-- name    : PositivityTheory.Rg.Sw.Glob.GenFinLocHf.locFE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T22:08:05.52543+00:00
-- url     : https://prove2.me/theorems/1def8b56-2682-5361-b06e-a6f62ea0d503
-- title:
--   Gen Fin Loc Hf: loc FE
-- statement:
--   The Gen Fin Loc Hf construction uses the loc FE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/IntegralUnitCoefficients/IsIntUnit.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/IntegralUnitCoefficients/IsIntUnit.lean#L14-L24

import Definitions.hex_04.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_IntegralUnitCoefficients_CompFinSigR
import Definitions.hex_97.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_IntegralUnitCoefficients_IsIntUnit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.AdelicU GlobalTheory.StdUnn IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocHf
open PositivityTheory.Rg.Sw.Glob.GenFinLocAH

theorem PositivityTheory.Rg.Sw.Glob.GenFinLocHf.locFE (hF : LocRedField) (hS : LocRedSplit) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (hfix : ∀ x, σ x = x ↔ x ∈ (algebraMap F E).range) (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    (M M' : Matrix (Fin (n + n)) (Fin (n + n)) (Fv F v ⊗[F] E)) (hM : ∀ i j, M i j ∈ intLoc F E v) (hM' : ∀ i j, M' i j ∈ intLoc F E v)
    (hMM : M * M' = 1) (hU : Formalism.UG.cT (sigR (Fv F v) σ) M * J2 (Fv F v ⊗[F] E) n * M = J2 (Fv F v ⊗[F] E) n) :
    ∃ (a : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (I : Finset (Fin n)), (∀ i j, a i j ∈ intLoc F E v) ∧
      (a.det ∈ intLoc F E v ∧ ∃ z' ∈ intLoc F E v, a.det * z' = 1) ∧
      ((blkDm (M * GlobalTheory.StdUnn.blk4 a 0 0 ((a.map (sigR (Fv F v) σ)).transpose)⁻¹ * wIm I)).det ∈ intLoc F E v ∧
        ∃ z' ∈ intLoc F E v, (blkDm (M * GlobalTheory.StdUnn.blk4 a 0 0 ((a.map (sigR (Fv F v) σ)).transpose)⁻¹ * wIm I)).det * z' = 1) := by sorry

-- Prove2me | Theorems.hex_28.hex_96.Thm_Formalism_FourierDecayAlt_P_PBL_exists_norm_bound_three_families
-- name    : Formalism.FourierDecayAlt.P.PBL.exists_norm_bound_three_families
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:27:51.778821+00:00
-- url     : https://prove2.me/theorems/28966c12-436f-5a61-948e-1b6d31d797bf
-- title:
--   PBL: exists norm bound three families
-- statement:
--   The PBL construction uses the exists norm bound three families property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsNormBoundThreeFamilies.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsNormBoundThreeFamilies.lean#L65-L73

import Definitions.hex_82.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalBuiltPlaces
import Definitions.hex_d9.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbFormPos
import Definitions.hex_24.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWaveMain
import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
import Definitions.hex_37.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFCstmt
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBD
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {S : Type} {Bs : B.RealPlaceData k ρ Wp Wq}

theorem Formalism.FourierDecayAlt.P.PBL.exists_norm_bound_three_families [Fintype (Wd.Ix S)] {S' S'' : Type} [Fintype (Wd.Ix S')] [Fintype (Wd.Ix S'')]
    {x : Wd.Ix S → B.Mat k ρ → (Wq →L[ℂ] Wp)} {y : Wd.Ix S' → B.Mat k ρ → (Wq →L[ℂ] Wp)}
    {z : Wd.Ix S'' → B.Mat k ρ → (Wq →L[ℂ] Wp)} (hx : CV Bs x) (hy : CV Bs y) (hz : CV Bs z) :
    ∃ ε, 0 < ε ∧ NV Bs ε x ∧ NV Bs ε y ∧ NV Bs ε z := by sorry

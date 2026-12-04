-- Prove2me | Theorems.hex_31.hex_53.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_ck_at
-- name    : Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.ck_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:32:11.054991+00:00
-- url     : https://prove2.me/theorems/31530c3b-3918-596b-b080-12b4ea11e69b
-- title:
--   Partial Bessel Left Word Lemmas: ck at
-- statement:
--   The Partial Bessel Left Word Lemmas construction uses the ck at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L294-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PartialBesselSmoothCompactSupport.lean#L294-L482

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.ck_at (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k n Wp Wq) (e : p + ρ = n)
    {H : Mat k n → (Wq →L[ℂ] Wp)} {Cs : Set (Mat k n)} (hH : CkOn ⊤ (GV k n) H) (hCs : IsCompact Cs)
    (hHC : ∀ g ∈ GV k n, g ∉ Cs → H g = 0) {Ω : Set (Mat k n)} (hP : PartialBesselProperness.Proper Bj B0 e Cs Ω)
    (m : ℕ) {g0 : Mat k n} (hg0 : g0 ∈ GV k n) (hgU : iotL k n g0 ∈ Ω) :
    ∃ (U' : Set (Mat k n)) (F' : Mat k n → (Wq →L[ℂ] Wp)), IsOpen U' ∧ g0 ∈ U' ∧
      ContDiffOn ℝ ((m : ℕ) : WithTop ℕ∞) F' U' ∧
      ∀ g ∈ U', g ∈ GV k n → Gt Bj e (fun y => PBG.Kr B0 H (iotL k n y)) g = F' g := by sorry

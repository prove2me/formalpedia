-- Prove2me | Theorems.hex_2d.hex_76.Thm_CVQKD_Discrete_rotated_tensor_score
-- name    : CVQKD.Discrete.rotated_tensor_score
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:38:03.461568+00:00
-- url     : https://prove2.me/theorems/2d76dc6d-b9e6-54fc-a31b-6bddf6a7a60e
-- title:
--   rotated tensor score (Discrete.Recovery.RecordKets)
-- statement:
--   In the `CVQKD.Discrete.Recovery.RecordKets` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.rotated_tensor_score`) establishes the following result: The rotated continuous field is the output of the actual simultaneous action. The discrete samples and disk charges remain at the unrotated y.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 10, importing 14 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.rotated_tensor_score` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.rotated_tensor_score {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Outcome n) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i) (ψ : EveSpace (Occupation (ABModes n)) H) (R : H →L[ℂ] G) (U : ModeUnitary n) : ∑ r, samplePrice s h a q (WithLp.ofLp y) r * mass (R (eveBra (abAc...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/RecordKets.lean#L118-L142

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Literal product kets on the full AB occupation indices. Bob's recorded
coordinate y represents the coherent ket with amplitude conjugate(y). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m : ℕ}
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.Discrete.rotated_tensor_score {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Outcome n)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i)
    (ψ : EveSpace (Occupation (ABModes n)) H) (R : H →L[ℂ] G) (U : ModeUnitary n) :
    ∑ r, samplePrice s h a q (WithLp.ofLp y) r *
      mass (R (eveBra (abAction n U (recordSample L r y)) ψ)) ≤
      (∏ i, ENNReal.ofReal (c i)) * ∫⁻ x : Outcome n, fieldPrice s h a (WithLp.ofLp y)
        (WithLp.ofLp x) * mass (R (recordVector ψ (recordAction n U (x,y)))) := by sorry

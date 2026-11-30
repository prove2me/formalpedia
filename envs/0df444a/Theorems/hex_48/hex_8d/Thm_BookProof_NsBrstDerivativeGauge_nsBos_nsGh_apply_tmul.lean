-- Prove2me | Theorems.hex_48.hex_8d.Thm_BookProof_NsBrstDerivativeGauge_nsBos_nsGh_apply_tmul
-- name    : BookProof.NsBrstDerivativeGauge.nsBos_nsGh_apply_tmul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T12:07:33.229922+00:00
-- url     : https://prove2.me/theorems/488d09dc-cb61-4258-b3f8-1515d5f794b2
-- title:
--   `BookProof.NsBrstDerivativeGauge.nsBos_nsGh_apply_tmul` (S : Module.End ℂ NSAlg) (T : Module.End ℂ nsGhostSpace) (p : NSAlg) (w : nsGhostSpace) : (nsBos S * nsGh T) (p ⊗ₜ[ℂ] w) = S
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsBrstDerivativeGauge`.
--
--   `BookProof.NsBrstDerivativeGauge.nsBos_nsGh_apply_tmul` (S : Module.End ℂ NSAlg) (T : Module.End ℂ nsGhostSpace) (p : NSAlg) (w : nsGhostSpace) : (nsBos S * nsGh T) (p ⊗ₜ[ℂ] w) = S p ⊗ₜ[ℂ] T w
--
--   Formalization note: Lean 4 identifier `BookProof.NsBrstDerivativeGauge.nsBos_nsGh_apply_tmul`.

-- Generated from ChapterNsBrstDerivativeGauge.lean — theorem BookProof.NsBrstDerivativeGauge.nsBos_nsGh_apply_tmul
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Definitions.hex_24.hex_8a.Def_ChapterNavierStokesGaugeY2
import Mathlib
import Definitions.hex_52.hex_97.Def_ChapterNsBrstDerivativeGauge
import Definitions.hex_22.hex_86.Def_ChapterNavierStokesGaugeY
open BookProof.NavierStokesGaugeY
open BookProof.NsBrstDerivativeGauge



open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge
open BookProof.NavierStokesGaugeY BookProof.NavierStokesGaugeY2

noncomputable section

theorem BookProof.NsBrstDerivativeGauge.nsBos_nsGh_apply_tmul (S : Module.End ℂ NSAlg) (T : Module.End ℂ nsGhostSpace)
    (p : NSAlg) (w : nsGhostSpace) :
    (nsBos S * nsGh T) (p ⊗ₜ[ℂ] w) = S p ⊗ₜ[ℂ] T w := by sorry

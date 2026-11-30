-- Prove2me | Theorems.hex_04.hex_9e.Thm_BookProof_NsBrstDerivativeGauge_ghostComponent_tmul
-- name    : BookProof.NsBrstDerivativeGauge.ghostComponent_tmul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T12:08:09.849314+00:00
-- url     : https://prove2.me/theorems/049e131c-8e4e-423f-9879-5ea7f8d8767c
-- title:
--   `BookProof.NsBrstDerivativeGauge.ghostComponent_tmul` (p : NSAlg) (w : nsGhostSpace) : ghostComponent (p ⊗ₜ[ℂ] w) = (MvPolynomial.aeval (fun _ => (0 : ℂ)) p) • w
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsBrstDerivativeGauge`.
--
--   `BookProof.NsBrstDerivativeGauge.ghostComponent_tmul` (p : NSAlg) (w : nsGhostSpace) : ghostComponent (p ⊗ₜ[ℂ] w) = (MvPolynomial.aeval (fun _ => (0 : ℂ)) p) • w
--
--   Formalization note: Lean 4 identifier `BookProof.NsBrstDerivativeGauge.ghostComponent_tmul`.

-- Generated from ChapterNsBrstDerivativeGauge.lean — theorem BookProof.NsBrstDerivativeGauge.ghostComponent_tmul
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

theorem BookProof.NsBrstDerivativeGauge.ghostComponent_tmul (p : NSAlg) (w : nsGhostSpace) :
    ghostComponent (p ⊗ₜ[ℂ] w) = (MvPolynomial.aeval (fun _ => (0 : ℂ)) p) • w := by sorry

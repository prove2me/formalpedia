-- Prove2me | Theorems.hex_1c.hex_59.Thm_GlobalTheory_JR_OrbitProper_companionMatrixOfCoeffs_pow_mulVec_first_basis
-- name    : GlobalTheory.JR.OrbitProper.companionMatrixOfCoeffs_pow_mulVec_first_basis
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:39:31.695414+00:00
-- url     : https://prove2.me/theorems/1c590142-0e5d-4ee0-8729-d56d52321a74
-- title:
--   Orbit Proper: companion Matrix Of Coeffs pow mul Vec first basis
-- statement:
--   The Orbit Proper construction uses the companion Matrix Of Coeffs pow mul Vec first basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisOrbitInvariantMapProper.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisOrbitInvariantMapProper.lean#L9-L21

import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_5a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitInvariantMapProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.OrbitProper
variable {r : ℕ} {k : Type} [CommRing k]

theorem GlobalTheory.JR.OrbitProper.companionMatrixOfCoeffs_pow_mulVec_first_basis (p : Fin r → k) (n : ℕ) (hn : n < r) :
    (companion p ^ n) *ᵥ (fun i : Fin r => if (i : ℕ) = 0 then (1 : k) else 0) = Pi.single (⟨n, hn⟩ : Fin r) 1 := by sorry

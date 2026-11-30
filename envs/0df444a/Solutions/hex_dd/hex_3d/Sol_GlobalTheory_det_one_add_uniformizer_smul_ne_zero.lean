-- Prove2me | solution 1 for GlobalTheory.det_one_add_uniformizer_smul_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:06:21.531922+00:00
-- url     : https://prove2.me/submissions/0b3c2d29-d230-45b7-9215-88c57fd57bf5

import Mathlib
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCosetTranslateMemOfCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {r : ℕ} {ϖ : O} (hϖ : Irreducible ϖ)
    (a : Matrix (Fin r) (Fin r) O) : (1 + ϖ • a).det ≠ 0 := by
  intro h
  have hres : IsLocalRing.residue O ϖ = 0 :=
    (IsLocalRing.residue_eq_zero_iff ϖ).2 ((IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit)
  have hm : (IsLocalRing.residue O).mapMatrix (1 + ϖ • a) = 1 := by
    ext i j
    simp [Matrix.one_apply, hres, apply_ite (IsLocalRing.residue O)]
  have h1 : IsLocalRing.residue O ((1 + ϖ • a).det) = 1 := by
    rw [RingHom.map_det, hm, Matrix.det_one]
  rw [h, map_zero] at h1
  exact zero_ne_one h1
end GlobalTheory

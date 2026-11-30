-- Prove2me | solution 1 for GlobalTheory.HermNbr.nb_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:18:59.384868+00:00
-- url     : https://prove2.me/submissions/0799bdc1-f0cc-4796-b2cd-97a8e3f3934a

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Theorems.hex_fb.hex_77.Thm_GlobalTheory_HermNbr_mem_nb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.HermNbr
theorem _root_.solution {cK : K ≃+* K} {J : Matrix (Fin r) (Fin r) K} {L : Submodule O (Fin r → K)}
    {v1 v2 : Fin r → K} (hp : perp cK J L v1 = perp cK J L v2) (h : v2 - v1 ∈ perp cK J L v1) :
    nb cK J L v1 = nb cK J L v2 := by
  ext x
  rw [mem_nb, mem_nb]
  constructor
  · rintro ⟨m, hm, a, rfl⟩
    refine ⟨m - a • (v2 - v1), hp ▸ sub_mem hm (Submodule.smul_mem _ a h), a, ?_⟩
    rw [smul_sub]; abel
  · rintro ⟨m, hm, a, rfl⟩
    refine ⟨m + a • (v2 - v1), add_mem (hp ▸ hm) (Submodule.smul_mem _ a h), a, ?_⟩
    rw [smul_sub]; abel
end GlobalTheory.HermNbr

-- Prove2me | solution 1 for GlobalTheory.K5.Reb.isClo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:25:58.444392+00:00
-- url     : https://prove2.me/submissions/0e67f211-d979-4626-a4e9-4647d39daf55

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundaryStatement
import Definitions.hex_37.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameterStatement
import Definitions.hex_db.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricLevelH1Coboundary
import Theorems.hex_e1.hex_ae.Thm_GlobalTheory_K5_Reb_comp_jj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Reb
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {T : GlobalTheory.K5.Tower p Ω} {L : ℕ} {ψ : O0 p →+* Ω}
namespace GlobalTheory.K5.Reb
theorem _root_.solution (hΩ : IsClo p Ω) (hψ : IsReb T L ψ) : IsClo p (RebT Ω ψ) where
  inj := hψ.inj
  alg := by
    refine ⟨fun (x : Ω) => ?_⟩
    obtain ⟨f, hf, h⟩ := hΩ.alg.isAlgebraic x
    have hinj : Function.Injective (jj hψ) := by
      intro a b hab
      apply hΩ.inj
      rw [← comp_jj hψ, RingHom.comp_apply, RingHom.comp_apply, hab]
    refine ⟨f.map (jj hψ), (Polynomial.map_ne_zero_iff hinj).2 hf, ?_⟩
    show eval₂ ψ x (f.map (jj hψ)) = 0
    rw [eval₂_map, comp_jj, ← aeval_def]
    exact h
  clo := hΩ.clo
end GlobalTheory.K5.Reb

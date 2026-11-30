-- Prove2me | solution 1 for LateralTheory.E.FibreEqvPf.eqv_snd_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:05.36733+00:00
-- url     : https://prove2.me/submissions/357ee413-57b4-40f5-8aae-bf7b64c3927f

import Definitions.hex_0a.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibStalkPf
import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Theorems.hex_46.hex_b9.Thm_LateralTheory_E_FibreEqvPf_eqv_snd_snd
import Theorems.hex_f7.hex_88.Thm_LateralTheory_E_FibStalkPf_eqv_comp
import Theorems.hex_c3.hex_7f.Thm_LateralTheory_E_FibStalkPf_eqv_iso
import Theorems.hex_b6.hex_1f.Thm_LateralTheory_E_FibStalkPf_eqv_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.FibPf LateralTheory.E.FibClosedPf LateralTheory.E.FibStalkPf
open LateralTheory LateralTheory.E LateralTheory.E.FibreEqvPf
namespace LateralTheory.E.FibreEqvPf
theorem _root_.solution {q : ℕ} {i : ℤ} {Z S K K' : Scheme.{0}} (c : Z ⟶ S) (T : K ⟶ S) (ρ : K' ⟶ K) [IsIso ρ]
    (h : Eqv _ (sch.map (pullback.snd c T)) (tw q i)) : Eqv _ (sch.map (pullback.snd c (ρ ≫ T))) (tw q i) := by
  rw [← eqv_snd_snd]
  have w : sch.map (pullback.snd (pullback.snd c T) ρ) ≫ sch.map ρ = sch.map (pullback.fst (pullback.snd c T) ρ) ≫ sch.map (pullback.snd c T) := by
    rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]
  refine eqv_left (g := sch.map ρ) ?_ (eqv_iso (asIso ρ) q i)
  rw [w]
  exact eqv_comp (eqv_iso (asIso (pullback.fst (pullback.snd c T) ρ)) q i) h
end LateralTheory.E.FibreEqvPf

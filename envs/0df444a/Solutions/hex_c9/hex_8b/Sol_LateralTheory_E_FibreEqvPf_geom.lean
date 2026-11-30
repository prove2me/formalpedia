-- Prove2me | solution 1 for LateralTheory.E.FibreEqvPf.geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:08.898144+00:00
-- url     : https://prove2.me/submissions/3ef2b266-1d66-441f-bc2c-9b32bafcf6f6

import Definitions.hex_0a.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibStalkPf
import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Theorems.hex_46.hex_b9.Thm_LateralTheory_E_FibreEqvPf_eqv_snd_snd
import Theorems.hex_f7.hex_88.Thm_LateralTheory_E_FibStalkPf_eqv_comp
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
theorem _root_.solution (H : Hyp) (h0 : HZero) (hA : AICAcyc) (hS : StalkSHS) (hF : StalkFib) (q : ℕ) (i : ℤ) {Z S : Scheme.{0}}
    (c : Z ⟶ S) [QuasiCompact c] [QuasiSeparated c] [IsDominant c] (hZs : AICSch Z) (hSs : AICSch S)
    (hB : ∀ (B : Type) [CommRing B] [IsLocalRing B], SH B → IsUnit (q : B) → ∀ t : Spec (CommRingCat.of B) ⟶ S, PB q i (pullback.snd c t))
    (x : S) (hu : IsUnit (q : S.presheaf.stalk x)) :
    Eqv _ (sch.map (pullback.snd c (cpt (S.presheaf.stalk x) ≫ S.fromSpecStalk x))) (tw q i) := by
  have hsh := hS S hSs x
  obtain ⟨_, _⟩ := id hsh
  have hx := hF H h0 hA q i c hZs hSs x hu
  have hpb : Eqv _ (sch.map (pullback.fst (pullback.snd c (S.fromSpecStalk x)) (cpt (S.presheaf.stalk x)))) (tw q i) :=
    hB _ hsh hu (S.fromSpecStalk x)
  have hE1 : Eqv _ (sch.map (cpt (S.presheaf.stalk x))) (tw q i) := H.e1 q _ (IsLocalRing.maximalIdeal _) hu i
  rw [← eqv_snd_snd]
  refine eqv_left (g := sch.map (cpt (S.presheaf.stalk x))) ?_ hE1
  rw [← Functor.map_comp, ← pullback.condition, Functor.map_comp]
  exact eqv_comp hpb hx
end LateralTheory.E.FibreEqvPf

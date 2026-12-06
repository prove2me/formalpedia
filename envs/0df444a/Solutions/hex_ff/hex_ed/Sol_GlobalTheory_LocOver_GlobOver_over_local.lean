-- Prove2me | solution 1 for GlobalTheory.LocOver.GlobOver.over_local
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:25:46.708485+00:00
-- url     : https://prove2.me/submissions/c997f82b-5864-4226-8abe-88e53d778b57

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_b0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalFramePairsDifferIsometryUnitriangularStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitRepsOver
import Definitions.hex_a6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermLiesOverLocalDatumAfterIsometry
import Theorems.hex_89.hex_80.Thm_Formalism_L2_SG_GramJoint_Tu_pos
import Theorems.hex_e7.hex_1c.Thm_GlobalTheory_LocOver_GlobOver_isTerm_move
import Theorems.hex_7a.hex_59.Thm_GlobalTheory_LocOver_GlobOver_tri_map
import Theorems.hex_f4.hex_53.Thm_GlobalTheory_LocOver_GlobOver_tri_trans
import Theorems.hex_f5.hex_c6.Thm_GlobalTheory_LocOver_locU_isTerm
import Theorems.hex_9f.hex_71.Thm_GlobalTheory_LocOver_orbit_reps_over
import Theorems.hex_a6.hex_66.Thm_GlobalTheory_LocOver_tri_scaled
import Theorems.hex_3d.hex_e9.Thm_GlobalTheory_T_exists_datum_of_two_congruent_frames
import Theorems.hex_4a.hex_07.Thm_GlobalTheory_T_rationalFramePairs_differ_isometry_unitriangular
import Theorems.hex_a0.hex_b6.Thm_GlobalTheory_T_rational_isometry_extends_local_isometry
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.GlobOver
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : ∀ (D : D7) (Z : LocDat D), ∀ (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V), IsRowLat D F0 Λ → ∀ F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E), PD D Λ (lf D F0) u' F' → Gval (lf D F0) F' ≠ 0 → ∀ (w : Point D.host.E (D.R.rS + 1)) (F00 : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F'0 : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)), IsInCell (ZhatOM (ZhatL (lf D F0) F')) w → ZhatOM (ZhatL F00 F'0) = ptMat w → ∀ (p : PlF D) (P : LocNG.FPair (locH Z p) D.R.rS), AtBase Z p F00 F'0 (Tu D u) (Tu D u') P → ∃ d, Over P d (locU Z p Λ (lf D F0) F' (Tu D u) (Tu D u')) := by
  intro D Z u u' F0 Λ hrow F' hPD hG w F00 F'0 hcell hpt p P hAt
  have hT : ((Tu D u : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (Formalism.L2.SG.GramJoint.Tu_pos D u).ne'
  have hT' : ((Tu D u' : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (Formalism.L2.SG.GramJoint.Tu_pos D u').ne'
  obtain ⟨-, γ, hγ, hA, hA'⟩ := GlobalTheory.T.rationalFramePairs_differ_isometry_unitriangular D (lf D F0) F00 F' F'0 w hT hT' hG hcell hpt
  obtain ⟨g, hext, hgU, -, -, -⟩ := GlobalTheory.T.rational_isometry_extends_local_isometry D Z p γ hγ
  obtain ⟨ht0, htri0⟩ := locU_isTerm D Z u u' F0 Λ hrow F' hPD hG p
  have hOK : (Z.M p).OK := (Z.agree p).1
  obtain ⟨A, hAu, hAc⟩ := hA
  obtain ⟨A', hA'u, hA'c⟩ := hA'
  obtain ⟨Ap, hAp, -⟩ := tri_scaled D Z _ _ A hAu hAc
  obtain ⟨Ap', hAp', -⟩ := tri_scaled D Z _ _ A' hA'u hA'c
  have hext' : ∀ x, g (baseChange₂ D p x) = baseChange₂ D p (γ x) := hext
  have hmove : ∀ f : Fin (D.R.rS + 1) → (VS D).V,
      (fun a => g (scaled Z p f a)) = scaled Z p (fun a => γ (f a)) := by
    intro f
    funext a
    simp only [scaled, map_smul, hext']
  set t := locU Z p Λ (lf D F0) F' (Tu D u) (Tu D u') with ht_def
  have hf : Tri (D.s.atP p).Ep P.A.f (move g t).f := by
    rw [hAt.1]
    have h1 : (move g t).f = fun a => g (scaled Z p (frame (lf D F0)) a) := rfl
    rw [h1, hmove (frame (lf D F0))]
    exact ⟨Ap p, hAp p⟩
  have hf' : Tri (D.s.atP p).Ep P.B.f (move g t).f' := by
    rw [hAt.2.1]
    have h1 : Tri (D.s.atP p).Ep (fun a => g (scaled Z p (frame F') a)) (fun a => g (t.f' a)) :=
      tri_map (g : Vp D p →ₗ[(D.s.atP p).Ep] Vp D p) htri0
    rw [hmove (frame F')] at h1
    exact tri_trans ⟨Ap' p, hAp' p⟩ h1
  obtain ⟨d, hd⟩ := GlobalTheory.T.exists_datum_of_two_congruent_frames (Z.M p) hOK (locH Z p) D.R.rS P (move g t)
    (isTerm_move (locH Z p) hgU ht0) hAt.2.2.1.symm hAt.2.2.2.symm hf hf'
  refine ⟨d, ?_⟩
  unfold Over
  exact ⟨g, hgU, d, (orbit_reps_over (Z.M p) hOK (locH Z p) D.R.rS P).1.refl d, hd⟩

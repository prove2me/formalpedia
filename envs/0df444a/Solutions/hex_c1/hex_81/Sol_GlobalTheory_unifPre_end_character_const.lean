-- Prove2me | solution 1 for GlobalTheory.unifPre_end_character_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:57:31.188584+00:00
-- url     : https://prove2.me/submissions/b09742cf-6739-45a6-be4c-24d8787d7ed6

import Mathlib
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismCharacterMapConstant
import Theorems.hex_ff.hex_9b.Thm_GlobalTheory_EndConst_acts_of_torusEndOf
import Theorems.hex_e8.hex_cf.Thm_GlobalTheory_EndConst_acts_unique
import Theorems.hex_a4.hex_9a.Thm_GlobalTheory_EndConst_acts_down
import Theorems.hex_d4.hex_f3.Thm_GlobalTheory_gtCoord_end_torus_abelian
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory
open EndConst
namespace GlobalTheory
theorem _root_.solution : LL → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R), AdmBase R I → ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (aG : G ⟶ G), IsMonHom aG → ∃ h : D.toPre.X →+ D.toPre.X, ∀ e, ∃ t : splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D.toPre.X ⟶ splitTorus _ D.toPre.X, TorusEndOf D.toPre.X h t ∧ (U.gt e).i ≫ (Over.pullback (thick R I e)).map aG = t ≫ (U.gt e).i := by
  intro hL R _ _ I hR D A G _ _ U aG haG
  have ex := fun e => (gtCoord_end_torus_abelian hL R I hR D.toPre e G (U.gt e)
    ((Over.pullback (thick R I e)).map aG) inferInstance).1.exists
  choose h t ht hi using ex
  obtain ⟨-, -, -, hC⟩ := hR
  have down : ∀ (e : ℕ) (f : D.toPre.X → D.toPre.X),
      Acts (U.gt e) ((Over.pullback (thick R I e)).map aG).left f →
      Acts (U.gt 0) ((Over.pullback (thick R I 0)).map aG).left f := by
    intro e f
    induction e with
    | zero => exact id
    | succ e ih => exact fun k => ih (acts_down U aG k)
  refine ⟨h 0, fun e => ⟨t e, ?_, hi e⟩⟩
  rw [← acts_unique _ (down e _ (acts_of_torusEndOf _ _ (ht e) (hi e)))
    (acts_of_torusEndOf _ _ (ht 0) (hi 0))]
  exact ht e
end GlobalTheory

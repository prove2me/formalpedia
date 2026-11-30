-- Prove2me | solution 1 for GlobalTheory.isAmpleLB_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:25:15.756422+00:00
-- url     : https://prove2.me/submissions/d89c9d75-1d57-41ae-95dd-e3773d6021ad

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Theorems.hex_fb.hex_c8.Thm_GlobalTheory_IsAmpleLB_pull_of_isImmersion
import Theorems.hex_21.hex_aa.Thm_GlobalTheory_IsAmpleLB_pull_of_isPullback
import Theorems.hex_23.hex_bc.Thm_GlobalTheory_isAmpleLB_congr
import Theorems.hex_9f.hex_b2.Thm_GlobalTheory_IsAmpleLB_exists_isImmersion
import Theorems.hex_2f.hex_f4.Thm_GlobalTheory_IsAmpleLB_isQProjOver
import Theorems.hex_dc.hex_b1.Thm_GlobalTheory_isProjOver_comp_of_isFinite
import Theorems.hex_57.hex_eb.Thm_GlobalTheory_relAmple_of_isAbelianScheme
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_IsAmpleLB_pull_of_isAffineHom
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw GlobalTheory.ProjSpace GlobalTheory.LBGerm
variable {X Y Z S : Scheme.{0}}
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
theorem _root_.solution :
    (∀ {X : Scheme.{0}} {L M : LB X}, L.IsLB → M.IsLB → LBIso L M → (IsAmpleLB L ↔ IsAmpleLB M)) ∧
    (∀ {X : Scheme.{0}} {L : LB X} {n : ℕ}, L.IsLB → 1 ≤ n → (IsAmpleLB (lbPow L n) ↔ IsAmpleLB L)) ∧
    (∀ {X Y : Scheme.{0}} {L : LB X} (f : Y ⟶ X), IsAffineHom f → IsAmpleLB L → IsAmpleLB (L.pull f)) ∧
    (∀ {X Y S S' : Scheme.{0}} {L : LB X} {π : Y ⟶ X} {f' : Y ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S},
      IsPullback π f' f g → IsAffineHom g → IsAmpleLB L → IsAmpleLB (L.pull π)) ∧
    (∀ {X Y : Scheme.{0}} {L : LB X} (f : Y ⟶ X), IsImmersion f → QuasiCompact f → IsAmpleLB L →
      IsAmpleLB (L.pull f)) ∧
    (∀ {X : Scheme.{0}} {L M N : LB X}, IsAmpleLB L → IsGenerated M → N.IsLB →
      (∃ t : (LB.div (LB.div N L) M).Gen, t.IsGen) → IsAmpleLB N) ∧
    (∀ (R : Type) [CommRing R] (N : ℕ), IsAmpleLB (O1 R N)) ∧
    (∀ {R : Type} [CommRing R] {X : Scheme.{0}} {L : LB X} (f : X ⟶ Sp R), LocallyOfFiniteType f → IsAmpleLB L →
      (∃ n, 1 ≤ n ∧ ∃ (M : ℕ) (t : Fin (M + 1) → (lbPow L n).Sec) (ht : ⨆ i, nonzeroLocus (t i) = ⊤),
        IsImmersion (toProj f t ht)) ∧ IsQProjOver f) ∧
    (∀ {R : Type} [CommRing R] {X : Scheme.{0}} {L : LB X} (f : X ⟶ Sp R), IsProper f → IsAmpleLB L →
      (∃ n, 1 ≤ n ∧ ∃ (M : ℕ) (t : Fin (M + 1) → (lbPow L n).Sec), VeryAmpleBy f (lbPow L n) t) ∧ IsProjOver f) ∧
    (∀ {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left}, IsAbelianScheme A → L.IsLB →
      (∀ U : S.Opens, IsAffineOpen U → IsAmpleLB (L.pull (A.hom ⁻¹ᵁ U).ι)) → RelAmple A L) ∧
    (∀ {R : Type} [CommRing R] {X Y : Scheme.{0}} (g : Y ⟶ X) (f : X ⟶ Sp R), IsFinite g → IsProjOver f →
      IsProjOver (g ≫ f)) ∧
    (∀ {X Y Z S : Scheme.{0}} {L : LB X} {M : LB Y} {N : LB Z} {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S},
      IsPullback p q f g → S.IsSeparated → IsAmpleLB L → IsAmpleLB M → N.IsLB →
      (∃ t : (LB.div (LB.div N (L.pull p)) (M.pull q)).Gen, t.IsGen) → IsAmpleLB N) ∧
    (∀ {S : Scheme.{0}} {G' G : Over S} {j : ℕ} {pr : Fin j → (G' ⟶ G)} {L : LB G.left}, IsAffine S →
      IsLimit (Fan.mk G' pr) → IsAmpleLB L → IsAmpleLB (boxLB L pr)) :=
  ⟨isAmpleLB_congr, fun hL hn => isAmpleLB_pow_iff hL hn, fun f _ h => h.pull_of_isAffineHom f, fun H _ h => h.pull_of_isPullback H,
    fun f _ _ h => h.pull_of_isImmersion f, IsAmpleLB.tensor_isGenerated, isAmple_projective_O_one,
    fun f _ h => ⟨h.exists_isImmersion f, h.isQProjOver f⟩, fun f _ h => ⟨h.exists_veryAmpleBy f, h.isProjOver f⟩,
    fun A _ _ hA hL h => relAmple_of_isAbelianScheme A hA hL h, fun g _ _ h => isProjOver_comp_of_isFinite g h,
    fun P _ hL hM hN H => hL.box hM hN P H, fun _ lim h => h.boxLB lim⟩
end GlobalTheory

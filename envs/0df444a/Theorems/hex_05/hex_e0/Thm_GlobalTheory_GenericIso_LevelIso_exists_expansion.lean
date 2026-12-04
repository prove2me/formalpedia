-- Prove2me | Theorems.hex_05.hex_e0.Thm_GlobalTheory_GenericIso_LevelIso_exists_expansion
-- name    : GlobalTheory.GenericIso.LevelIso.exists_expansion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:59:27.741883+00:00
-- url     : https://prove2.me/theorems/05e04b13-3346-56bf-88e2-02b16b325a65
-- title:
--   Level Iso: exists expansion
-- statement:
--   The Level Iso construction uses the exists expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExpandsGOfGenericRel.lean#L72-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExpandsGOfGenericRel.lean#L72-L90

import Mathlib
import Definitions.hex_0e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelIso
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExpandsGOfGenericRel
import Theorems.hex_3d.hex_7f.Thm_GlobalTheory_FieldBaseChange_exists_expansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericIso
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.RigidSections GlobalTheory.FamFieldPull GlobalTheory.ExpGTrans
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegData R I}
  {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G G' : Over (Spec (CommRingCat.of R))}
  [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']

theorem GlobalTheory.GenericIso.LevelIso.exists_expansion (hG : GlobalFnsSt) (hR : AdmBase R I) {U : Unif I D A G} {U' : Unif I D' A' G'}
    {hD : IsPullDeg (RingHom.id R) D.toPre D'.toPre} {j : ∀ e : ℕ, thickObj R I e G' ≅ thickObj R I e G}
    (hj : LevelIso U.toUnifPre U'.toUnifPre hD j) {k : ℕ} (hk : 1 ≤ k) (τ : H0 U.LG.L k)
    (f : ∀ α, D.toPre.SecB k α) (hE : ∀ e, U.ExpandsAt e k τ f) :
    ∃ (a : R) (τ' : H0 U'.LG.L k) (f' : ∀ α, D'.toPre.SecB k α), a ≠ 0 ∧ (∀ e, U'.ExpandsAt e k τ' f') ∧
      AgreeAll U.toUnifPre U'.toUnifPre hD j k (SecOps.secScale (scal G.hom a) τ) τ' ∧
      ∀ x, IsSecPull hD.w (D'.toPre.famφB x) (D.toPre.famφB (hD.xe x)) (DegPre.famε k) (prA hD) (f' x)
        (SecOps.secScale (scal D.toPre.P.A.hom a) (f (hD.xe x))) := by sorry

-- Prove2me | Theorems.hex_0a.hex_ce.Thm_GlobalTheory_ArcSpecialise_pmaps_of_genRel
-- name    : GlobalTheory.ArcSpecialise.pmaps_of_genRel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:00.406731+00:00
-- url     : https://prove2.me/theorems/0aceb525-a780-5779-b91c-3b8d2379a327
-- title:
--   Arc Specialise: pmaps of gen Rel
-- statement:
--   The Arc Specialise construction uses the pmaps of gen Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsPullFOfGenRel.lean#L53-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IsPullFOfGenRel.lean#L53-L70

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ArcPull_exists_down_om
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_ArcTransport_cub_push
import Theorems.hex_28.hex_d8.Thm_GlobalTheory_ArcTransport_genRel_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om pmaps_om exists_down_om mul_push)
open GlobalTheory.ArcTransport (unitStk genRel_val cub_push GtRel)
open scoped CategoryTheory.Obj
variable {X X' X'' Y Y' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {L'' : LB X''} {Φ : X' ⟶ X} {Ψ : X'' ⟶ X'}
  {K : Type} [Fintype K]
variable {F : Type} [Field F]

theorem GlobalTheory.ArcSpecialise.pmaps_of_genRel {w : LB.Iso L' (L.pull Φ)} {wD : LB.Iso L'' (L'.pull Ψ)} {w' : LB.Iso L'' (L.pull (Ψ ≫ Φ))}
    (T : Tri w wD w') (hw : PGen w) (hwD : PGen wD) (hL : L.IsLB) (hL' : L'.IsLB) (hL'' : L''.IsLB)
    {φ : K → (Y ⟶ X')} {pt₀ : K → (Sp F ⟶ X)} {pt : K → (Sp F ⟶ X'')} {ε : K → ℤ}
    {s : LB.Gen (LB.LinComb L' φ ε)} {t₀ : LB.Gen (LB.LinComb L pt₀ ε)} {t : LB.Gen (LB.LinComb L'' pt ε)}
    (hs : s.IsGen) (ht₀ : t₀.IsGen) (ht : t.IsGen) (π : Sp F ⟶ Y) (hπ : ∀ k, pt k ≫ Ψ = π ≫ φ k) (x : Fˣ)
    (H : ∀ (y : Sp F) J J', Good L y J → Good L' y J' →
      unitStk y x * vS t₀ y J = (∏ k, om w y J J' (π ≫ φ k) ^ ε k) * val s π y J')
    (H' : GenRel w' t t₀ (x : F)) : PMaps wD pt φ ε t s π := by sorry

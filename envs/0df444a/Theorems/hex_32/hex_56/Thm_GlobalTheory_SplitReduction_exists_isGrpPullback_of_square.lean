-- Prove2me | Theorems.hex_32.hex_56.Thm_GlobalTheory_SplitReduction_exists_isGrpPullback_of_square
-- name    : GlobalTheory.SplitReduction.exists_isGrpPullback_of_square
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:21:53.174789+00:00
-- url     : https://prove2.me/theorems/3256005c-9bbe-5513-bf7f-063d621d4e54
-- title:
--   Split Reduction: exists is Grp Pullback of square
-- statement:
--   The Split Reduction construction uses the exists is Grp Pullback of square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSemiAbelianModelSplitSpecialFibre.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSemiAbelianModelSplitSpecialFibre.lean#L96-L104

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_a7.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelSplitSpecialFibre
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SplitReduction
open IsLocalRing
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.SplitReduction.exists_isGrpPullback_of_square {R R₁ R₂ T K : Type} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing T]
    [CommRing K] {a : R →+* R₁} {b : R₁ →+* T} {c : R →+* R₂} {d : R₂ →+* T} (e : b.comp a = d.comp c)
    {u : K →+* R₁} {v : K →+* T} (e' : b.comp u = v) (G : Over (Sp R)) [GrpObj G] (A : Over (Sp K)) [GrpObj A]
    {φ : pullback G.hom (spMap a) ⟶ A.left} (hφ : IsGrpPullback ((Over.pullback (spMap a)).obj G) A (spMap u) φ) :
    ∃ ψ : pullback ((Over.pullback (spMap c)).obj G).hom (spMap d) ⟶ A.left,
      IsGrpPullback ((Over.pullback (spMap d)).obj ((Over.pullback (spMap c)).obj G)) A (spMap v) ψ := by sorry

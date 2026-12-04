-- Prove2me | Theorems.hex_02.hex_05.Thm_GlobalTheory_ZH_LinkMatrix_exists_comb
-- name    : GlobalTheory.ZH.LinkMatrix.exists_comb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:55:24.459217+00:00
-- url     : https://prove2.me/theorems/02050383-d159-521e-bc7a-033853c21ed1
-- title:
--   Link Matrix: exists comb
-- statement:
--   The Link Matrix construction uses the exists comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsInvertibleAdaptedBasisLinkMatrix.lean#L80-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsInvertibleAdaptedBasisLinkMatrix.lean#L80-L133

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_d8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleAdaptedBasisLinkMatrix
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_GenericSectionBasis_exists_comb
import Theorems.hex_30.hex_cd.Thm_GlobalTheory_SegreCoord_exists_comb
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LinkMatrix
open GlobalTheory.VVRank GlobalTheory.EmbPull GlobalTheory.FieldBaseChange

theorem GlobalTheory.ZH.LinkMatrix.exists_comb (hS : SecBaseChangeAnySt) {R K : Type} [CommRing R] [Field K] (P : PolAV (Sp R)) (n : ℕ)
    (hn : 1 ≤ n) {J : Type} [Fintype J] (s : J → LB.Sec (LPow P.A P.L n (baseOver (Sp R))))
    (hs : ∀ σ : LB.Sec (LPow P.A P.L n (baseOver (Sp R))), ∃ c : J → Γ((baseOver (Sp R)).left, ⊤),
      ∀ j, σ.f j = ∑ i, liftFun P.A _ (c i) * (s i).f j)
    (y : R →+* K) {Y : Scheme.{0}} {g : Y ⟶ P.A.left} {π : Y ⟶ Sp K} (H : IsPullback g π P.A.hom (spMap y)) :
    ∃ h : Y ⟶ (baseOver (Sp R) ⊗ P.A).left, h ≫ (snd (baseOver (Sp R)) P.A).left = g ∧
      ∀ t : LB.Sec (LB.LinComb P.L (K := Fin 1) (fun _ => g) (fun _ => (n : ℤ))), ∃ b : J → K,
        ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : Fin 1 → P.L.ι), r z ∈ LB.wchart P.L (fun _ => g) j →
          gs r z (LB.wchart P.L (fun _ => g) j) (t.f j) = ∑ i, constVal (r ≫ π) z (b i) *
            gs (r ≫ h) z (LB.wchart P.L (fun _ => (snd (baseOver (Sp R)) P.A).left) j) ((s i).f j) := by sorry

-- Prove2me | Theorems.hex_1c.hex_a8.Thm_GlobalTheory_Conormal_IsChart_exists_isBaseChange
-- name    : GlobalTheory.Conormal.IsChart.exists_isBaseChange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:30:11.623594+00:00
-- url     : https://prove2.me/theorems/1ca86c59-2c4c-5ea2-9e51-ffad4d8873c3
-- title:
--   Is Chart: exists is Base Change
-- statement:
--   The Is Chart construction uses the exists is Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAffineOpenAndIsPushout.lean#L537-L556
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAffineOpenAndIsPushout.lean#L537-L556

import Mathlib
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self homOfLinear homOfLinear_app)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections appLEAlgebra)
open GlobalTheory.DualPull (adj adj_app pull_ext appLE_resG resG_appLE)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.Conormal
variable {S S' S'' X X' X'' : Scheme.{0}}
variable {π : X ⟶ S} {e : S ⟶ X} {F F' : S.Modules} {U V V' : S.Opens} {W W' : X.Opens}
variable (he : e ≫ π = 𝟙 S)

theorem GlobalTheory.Conormal.IsChart.exists_isBaseChange [QuasiCompact e] (c : IsChart π e U W) {R A : Type}
    [CommRing R] [CommRing A] [Algebra R A] (ε : A →ₐ[R] R) [Algebra R Γ(S, U)]
    [Module R Γ(conormal e, U)] [IsScalarTower R Γ(S, U) Γ(conormal e, U)] (α : A →+* Γ(X, W))
    (po : IsPushout (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (algebraMap R Γ(S, U)))
      (CommRingCat.ofHom α) (π.appLE U W c.le_base))
    (hα : ∀ a, e.appLE W U c.le (α a) = algebraMap R Γ(S, U) (ε a)) :
    ∃ l : AugCot ε →ₗ[R] Γ(conormal e, U), IsBaseChange Γ(S, U) l ∧
      ∀ a, l (AugCot.d ε a) = d he c.le (α a) := by sorry

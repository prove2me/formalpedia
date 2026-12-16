-- Prove2me | solution 1 for GlobalTheory.T.exists_descentDatum_additive_lineBundle_isogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:23:33.669487+00:00
-- url     : https://prove2.me/submissions/8ad43a05-512e-419b-a6e1-cc5790e4cd01

import Mathlib
import Definitions.hex_2f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumAdditiveLineBundleIsogeny
import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumAdditiveLineBundleIsogenyStatement
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_dd.hex_0b.Thm_GlobalTheory_DescNorm_descentDatum_of_additive
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (A A' B : Over (Sp K)) [GrpObj A] [GrpObj A'] [GrpObj B] (q : A ⟶ A') (P : LB (A ⊗ B).left), IsAbelianScheme A → IsAbelianScheme A' → IsAbelianScheme B → IsMonHom q → IsFinite q.left → Flat q.left → Surjective q.left → P.IsLB → IsAdditive P → Triv (ev P (𝟙 A) (1 : A ⟶ B)) → (∀ (T : Over (Sp K)) (x : T ⟶ A), x ≫ q = 1 → Triv (ev P (fst T B ≫ x) (snd T B))) → ∃ φ : ∀ i j, Γ(pullback (q ▷ B).left (q ▷ B).left, GlobalTheory.LBDescent.chart (q ▷ B).left P i j)ˣ, GlobalTheory.LBDescent.DescCompat (q ▷ B).left P φ ∧ GlobalTheory.LBDescent.DescCocycle (q ▷ B).left P φ := by
  first | exact @GlobalTheory.DescNorm.descentDatum_of_additive | exact GlobalTheory.DescNorm.descentDatum_of_additive | (intros; apply GlobalTheory.DescNorm.descentDatum_of_additive <;> assumption)
end _root_.GlobalTheory.T

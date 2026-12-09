-- Prove2me | Theorems.hex_1f.hex_ca.Thm_P2M_GlobalTheory_IntFam_TermLift_gB_fam_T_7bce5294d8c6
-- name    : P2M_GlobalTheory_IntFam_TermLift_gB_fam_T_7bce5294d8c6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:11:18.403823+00:00
-- url     : https://prove2.me/theorems/1fca32df-7da2-5587-93ee-12fab3870a5a
-- title:
--   P2 M Global Theory Int Fam Term Lift g B fam T 7bce5294d8c6: P2 M Global Theory Int Fam Term Lift g B fam T 7bce5294d8c6
-- statement:
--   The P2 M Global Theory Int Fam Term Lift g B fam T 7bce5294d8c6 construction uses the P2 M Global Theory Int Fam Term Lift g B fam T 7bce5294d8c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeneratorCorrespondencePullback.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeneratorCorrespondencePullback.lean#L28-L34

import Mathlib
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratorCorrespondencePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IntFam
noncomputable section
open GlobalTheory GlobalTheory.IntFam GlobalTheory.IntFam.TermLift
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)

theorem P2M_GlobalTheory_IntFam_TermLift_gB_fam_T_7bce5294d8c6 (β : D.X) (i : Fin 4) : (gB D).left ≫ famφT D (𝟙_ _) β i = D.famφB β i := by sorry

alias «GlobalTheory».«IntFam».«TermLift».«gB_famφT» := P2M_GlobalTheory_IntFam_TermLift_gB_fam_T_7bce5294d8c6

-- Prove2me | Theorems.hex_06.hex_36.Thm_P2M_GlobalTheory_Koszul_d__apply_51edabd758c9
-- name    : P2M_GlobalTheory_Koszul_d__apply_51edabd758c9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:23.392468+00:00
-- url     : https://prove2.me/theorems/0636cb87-25e0-536d-94a9-d03279f6b615
-- title:
--   P2 M Global Theory Koszul d  apply 51edabd758c9: P2 M Global Theory Koszul d  apply 51edabd758c9
-- statement:
--   The P2 M Global Theory Koszul d  apply 51edabd758c9 construction uses the P2 M Global Theory Koszul d  apply 51edabd758c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KoszulResolutionThreeTermsExact.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KoszulResolutionThreeTermsExact.lean#L47-L47

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_1b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyRegularRelationsEqKoszulRelationsStatement
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KoszulResolutionThreeTermsExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.CatCoh GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Koszul
variable {O : Type} [CommRing O] {g : ℕ}

theorem P2M_GlobalTheory_Koszul_d__apply_51edabd758c9 (f : Fin g → O) (x : Fin (g.choose 2) → O) : d₂ f x = (skew x).mulVec f := by sorry

alias «GlobalTheory».«Koszul».«d₂_apply» := P2M_GlobalTheory_Koszul_d__apply_51edabd758c9

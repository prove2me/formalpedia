-- Prove2me | Theorems.hex_08.hex_b4.Thm_UpperTheory_flag_carries_eigenframe
-- name    : UpperTheory.flag_carries_eigenframe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:05:38.49029+00:00
-- url     : https://prove2.me/theorems/08b41e62-3510-5642-b04a-8205df07cd57
-- title:
--   Upper Theory: flag carries eigenframe
-- statement:
--   The Upper Theory construction uses the flag carries eigenframe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FlagCarriesEigenframe.lean#L116-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FlagCarriesEigenframe.lean#L116-L136

import Mathlib
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_90.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueRuleOfRegular
import Definitions.hex_02.hex_58.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCarriesEigenframe
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo
open UpperTheory.TriangularFrameMaps GlobalTheory.ShFam.Descent

theorem UpperTheory.flag_carries_eigenframe :
    ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {T : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F} (C : FlagCpt T e) (k : Type) [Field k] (q : Sp k ⟶ C.Y.X), (∃ (φ : c.F →+* k) (g : EigFrame T φ (q ≫ C.π ≫ genι T)), C.Carries q g) ∧ ∀ (φ : c.F →+* k) (x : Sp k ⟶ T.X) (g : EigFrame T φ x), C.Carries q g → x = q ≫ C.π ≫ genι T ∧ q ≫ C.π ≫ genStr T = spMap φ ∧ ∀ (φ' : c.F →+* k) (x' : Sp k ⟶ T.X) (g' : EigFrame T φ' x'), C.Carries q g' ↔ ∃ t, g.Tri (RingHom.id k) g' t := by sorry

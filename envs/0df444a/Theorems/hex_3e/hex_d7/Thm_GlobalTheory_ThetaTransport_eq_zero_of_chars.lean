-- Prove2me | Theorems.hex_3e.hex_d7.Thm_GlobalTheory_ThetaTransport_eq_zero_of_chars
-- name    : GlobalTheory.ThetaTransport.eq_zero_of_chars
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:43:16.959298+00:00
-- url     : https://prove2.me/theorems/3ed7d672-00a3-529f-8698-fc94104fa42a
-- title:
--   Theta Transport: eq zero of chars
-- statement:
--   The Theta Transport construction uses the eq zero of chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeIsogenyThetaGeneratorTransport.lean#L148-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeIsogenyThetaGeneratorTransport.lean#L148-L164

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport

theorem GlobalTheory.ThetaTransport.eq_zero_of_chars {G F : Type} [CommGroup G] [CommRing F] [IsDomain F] {n : ℕ} (δ : Fin n → G → Fˣ)
    (hδ : ∀ i a, ∃ u, ∀ b, δ i (a * b) = u * δ i b)
    (hsep : ∀ i j, (∀ a, δ i a * (δ i 1)⁻¹ = δ j a * (δ j 1)⁻¹) → i = j) (w : Fin n → F)
    (hw : ∀ a, ∑ i, (δ i a).val * w i = 0) (i : Fin n) : w i = 0 := by sorry

-- Prove2me | Theorems.hex_46.hex_43.Thm_P2M_GlobalTheory_T_exists_functionField_of_isDominant__ac8a97e254d6
-- name    : P2M_GlobalTheory_T_exists_functionField_of_isDominant__ac8a97e254d6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:06.806705+00:00
-- url     : https://prove2.me/theorems/4643cb19-8861-525e-a697-8afc9d2127e6
-- title:
--   P2 M Global Theory T exists function Field of is Dominant  ac8a97e254d6: P2 M Global Theory T exists function Field of is Dominant  ac8a97e254d6
-- statement:
--   The P2 M Global Theory T exists function Field of is Dominant  ac8a97e254d6 construction uses the P2 M Global Theory T exists function Field of is Dominant  ac8a97e254d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFunctionFieldOfIsDominantStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFunctionFieldOfIsDominantStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFunctionFieldOfIsDominant
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Definitions.hex_eb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFunctionFieldOfIsDominantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_functionField_of_isDominant__ac8a97e254d6 : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω) (X : Scheme.{0}) [IsIntegral X] (q : X ⟶ M.Z) [IsDominant q], ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra o Ω') (φ : Ω →ₐ[o] Ω') (pt : Sp Ω' ⟶ X), Set.range pt = {genericPoint X} ∧ (∀ x : Ω', ∃ (U : X.Opens) (f : Γ(X, U)), (U : Set X).Nonempty ∧ valF pt U f = x) ∧ pt ≫ q = spMap φ.toRingHom ≫ M.pt := by sorry

alias «GlobalTheory».«T».«exists_functionField_of_isDominant'» := P2M_GlobalTheory_T_exists_functionField_of_isDominant__ac8a97e254d6

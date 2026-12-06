-- Prove2me | Theorems.hex_21.hex_f4.Thm_GlobalTheory_VB_isVB_of_basis_stalk
-- name    : GlobalTheory.VB.isVB_of_basis_stalk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:10:30.688105+00:00
-- url     : https://prove2.me/theorems/21f4b1d8-b4c4-5196-876c-e55582cfafea
-- title:
--   VB: is VB of basis stalk
-- statement:
--   The VB construction uses the is VB of basis stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorBundleOfFreeStalks.lean#L47-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorBundleOfFreeStalks.lean#L47-L67

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_d4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalks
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory GlobalTheory.VB

theorem GlobalTheory.VB.isVB_of_basis_stalk (X : Scheme.{0}) [IsLocallyNoetherian X] (F : X.Modules)
    [GlobalTheory.QCoh.IsFiniteQC F] (r : ℕ)
    (h : ∀ x : X, Nonempty (Module.Basis (Fin r) (X.presheaf.stalk x) (F.presheaf.stalk x :))) :
    IsVB F r := by sorry

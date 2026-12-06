-- Prove2me | Theorems.hex_0b.hex_bf.Thm_GlobalTheory_CurveRootGeometry_QuotDeg_quot_deg
-- name    : GlobalTheory.CurveRootGeometry.QuotDeg.quot_deg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:53.312544+00:00
-- url     : https://prove2.me/theorems/0bbfdbbd-41b6-5060-b6ba-1b66e8385c18
-- title:
--   Quot Deg: quot deg
-- statement:
--   The Quot Deg construction uses the quot deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubDegsFreeModuleNonpos.lean#L121-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubDegsFreeModuleNonpos.lean#L121-L171

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_08.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubDegsFreeModuleNonpos
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.QuotDeg
open GlobalTheory.QCoh (IsFiniteQC)

theorem GlobalTheory.CurveRootGeometry.QuotDeg.quot_deg : ∀ (k : Type) [Field k] [IsAlgClosed k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)] [IsIntegral C], IsSmoothProjCurve k C →
  ∀ (O : Type) [CommRing O], Splits O k → ∀ (F F' : C.Modules) (g g' : ℕ), IsVB F g → IsVB F' g' →
  ∀ (ρ : O →+* End F) (ρ' : O →+* End F') (φ : F ⟶ F'), IsEquivariant ρ ρ' φ → Epi φ →
    (∃ r : ℕ, Nonempty (kernel φ ≅ GlobalTheory.QCoh.freeModule C (Fin r))) →
    (∀ σ : O →+* k, deg k (eigen ρ' (scal C σ)) = deg k (eigen ρ (scal C σ))) ∧
      ∀ d ∈ subDegs k F, ∃ d' ∈ subDegs k F', d ≤ d' := by sorry

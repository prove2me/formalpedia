-- Prove2me | Theorems.hex_12.hex_9f.Thm_GlobalTheory_CurveRootGeometry_EigenSeq_shortExact_eigen
-- name    : GlobalTheory.CurveRootGeometry.EigenSeq.shortExact_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:27.859003+00:00
-- url     : https://prove2.me/theorems/129f83ee-7f78-55ef-b884-a6dc6e39cfc9
-- title:
--   Eigen Seq: short Exact eigen
-- statement:
--   The Eigen Seq construction uses the short Exact eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionOfIso.lean#L43-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionOfIso.lean#L43-L67

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_34.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionOfIso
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
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.EigenSeq
variable {X : Scheme.{0}} {O : Type} [CommRing O] {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
  {κ : Type} {τ : κ → (O →+* k)}
variable [DecidableEq κ] (hτ : IsSplitBy τ)
include hτ
omit [DecidableEq κ]

theorem GlobalTheory.CurveRootGeometry.EigenSeq.shortExact_eigen [Fintype κ] {A B E : X.Modules} {ρA : O →+* End A} {ρB : O →+* End B}
    {ρE : O →+* End E} {f : A ⟶ B} {g : B ⟶ E} (hf : IsEquivariant ρA ρB f)
    (hg : IsEquivariant ρB ρE g) (w : f ≫ g = 0) (hS : (ShortComplex.mk f g w).ShortExact)
    (σ : O →+* k) (w' : eigenMap (scal X σ) hf ≫ eigenMap (scal X σ) hg = 0) :
    (ShortComplex.mk _ _ w').ShortExact := by sorry

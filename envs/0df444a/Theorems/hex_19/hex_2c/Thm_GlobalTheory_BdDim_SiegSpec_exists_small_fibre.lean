-- Prove2me | Theorems.hex_19.hex_2c.Thm_GlobalTheory_BdDim_SiegSpec_exists_small_fibre
-- name    : GlobalTheory.BdDim.SiegSpec.exists_small_fibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:50:45.915798+00:00
-- url     : https://prove2.me/theorems/192cb1f1-d11c-590d-9955-5b187db94a0e
-- title:
--   Sieg Spec: exists small fibre
-- statement:
--   The Sieg Spec construction uses the exists small fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgClosedDescentFibre.lean#L72-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgClosedDescentFibre.lean#L72-L114

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_7a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibrePointPolarizedStatement
import Definitions.hex_13.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDomainLiftPolarizedVarietyStatement
import Definitions.hex_12.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBoundSpecializesStatement
import Definitions.hex_58.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullback
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotGoodClassZeroSucc
import Definitions.hex_d8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgClosedDescentFibre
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BdDim GlobalTheory.BdDim.SiegSpec

theorem GlobalTheory.BdDim.SiegSpec.exists_small_fibre : GlobalTheory.Published.SiegelToroidalIntegral → ∀ (T : Formalism.L2.Pj.CDVR) (P : Out.PolAV (Sp T.V)) (σ : T.V →+* ℂ) (K : Type) [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (P₀ : Out.PolAV (Sp K)) (P₁ : Out.PolAV (Sp ℂ)) (φ : P₁.A.left ⟶ P.A.left) (φ₀ : P₁.A.left ⟶ P₀.A.left) (n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (r : T.V →+* k), Function.Injective σ → TrLe K n → IsPolFibre σ P P₁ φ → IsPolFibre ι P₀ P₁ φ₀ → ∃ (k₀ : Type) (_ : Field k₀) (_ : IsAlgClosed k₀) (ι₀ : k₀ →+* k) (B : Over (Sp k₀)) (_ : GrpObj B), TrLe k₀ n ∧ IsAbelianScheme B ∧ SameFibre P.A (spMap r) B (spMap ι₀) := by sorry

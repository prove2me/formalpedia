-- Prove2me | Theorems.hex_11.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_mem_eigSp_iff_forall
-- name    : GlobalTheory.CompanionTheory.Ar.LocFn.mem_eigSp_iff_forall
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:46:40.903175+00:00
-- url     : https://prove2.me/theorems/11467756-a140-4ec9-b2ab-7a1ab305caa7
-- title:
--   Loc Fn: mem eig Sp iff forall
-- statement:
--   The Loc Fn construction uses the mem eig Sp iff forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StableEigenAtComponentStalk.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StableEigenAtComponentStalk.lean#L19-L23

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_a0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCmEmbeddingEigenvectorSum
import Definitions.hex_88.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenAtComponentStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn

theorem GlobalTheory.CompanionTheory.Ar.LocFn.mem_eigSp_iff_forall {R V O : Type} [CommRing R] [AddCommGroup V] [Module R V] [CommRing O]
    (ρ : O →+* Module.End R V) (τ : O →+* R) (u : V) :
    u ∈ eigSp ρ τ ↔ ∀ a, ρ a u = τ a • u := by sorry

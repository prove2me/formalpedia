-- Prove2me | Theorems.hex_3d.hex_fe.Thm_GlobalTheory_PendOf_SecProof_typeV_le_ker
-- name    : GlobalTheory.PendOf.SecProof.typeV_le_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:31.418386+00:00
-- url     : https://prove2.me/theorems/3dfe1b7c-566b-5c0c-9172-3f805f1f4c06
-- title:
--   Sec Proof: type V le ker
-- statement:
--   The Sec Proof construction uses the type V le ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHecke.lean#L46-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyLocalisedFormsTypeSectionHecke.lean#L46-L98

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionToPointEigenspaces
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLocalisedFormsTypeSectionHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.SecProof
open GlobalTheory.EtaJoin.TypeTieProof Formalism.L2.NG Formalism.AUTREP ReciprocityTheory.Aut

theorem GlobalTheory.PendOf.SecProof.typeV_le_ker {D : D7} {M : MtFam D} (i : D.nd.Loc) (HT : HeckeTied D M) (HR : HeckeRational D M)
    (AV : AVTied D M) (HS : GlobalTheory.EtaJoin.HeckeScalar M i) (x0 : D.nd.X i)
    (φ : Module.Dual (FractionRing (D.nd.O i)) (TensorProduct (D.nd.O i) (FractionRing (D.nd.O i)) (D.nd.Mt i)))
    (hφ0 : ∀ x, x ≠ x0 → ∀ u ∈ heckeEig (D.nd.T i) (D.nd.act i) x, φ u = 0)
    (Ψ : D.what₂.Mt (D.nd.mu i) (D.nd.j i) →ₗ[ℂ] ℂ)
    (hΨ : ∀ y, Ψ (D.what₂.jMt _ _ y) = ioC i (φ (D.nd.prMt i y)))
    (P : D.naut.AV i) (hP : D.naut.ptV i P ≠ some x0) : D.naut.typeV i P ≤ LinearMap.ker Ψ := by sorry

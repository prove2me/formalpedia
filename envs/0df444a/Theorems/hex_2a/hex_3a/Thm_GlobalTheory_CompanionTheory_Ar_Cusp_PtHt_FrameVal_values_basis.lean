-- Prove2me | Theorems.hex_2a.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FrameVal_values_basis
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal.values_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:49:24.613457+00:00
-- url     : https://prove2.me/theorems/2a3ab630-0b9c-5e3d-8d7a-7852474536cb
-- title:
--   Frame Val: values basis
-- statement:
--   The Frame Val construction uses the values basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuesOfFrame.lean#L51-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuesOfFrame.lean#L51-L118

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_31.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal.values_basis {A Ω L Li V T I : Type} [CommRing A] [Field Ω] [Field L] [AddCommGroup Li] [Module Ω Li]
    [AddCommGroup V] [Module L V] [AddCommGroup T] [Module A T] [Fintype I] [DecidableEq I]
    (g : A →+* Ω) (hg : Function.Injective g) (v : A →+* L) (i : T →+ Li) (hi : ∀ (a : A) t, i (a • t) = g a • i t)
    (β : T →+ V) (hβ : ∀ (a : A) t, β (a • t) = v a • β t)
    (hlift : ∀ ψ : T →+ L, (∀ (a : A) t, ψ (a • t) = v a * ψ t) → ∃ F : V →ₗ[L] L, ∀ t, F (β t) = ψ t)
    (hgen : ∀ P : Submodule L V, (∀ t, β t ∈ P) → P = ⊤)
    (Vg : I → Submodule Ω Li) (hVg : iSupIndep Vg) (W : I → Submodule L V) (hW : iSupIndep W)
    (hdec : ∀ t, ∃ f : I → T, (∀ j, i (f j) ∈ Vg j) ∧ t = ∑ j, f j)
    (hβW : ∀ j t, i t ∈ Vg j → β t ∈ W j)
    (lab : I) {m : ℕ} (b : Fin m → T) (hb : LinearIndependent Ω fun k => i (b k))
    (hbV : ∀ k, i (b k) ∈ Vg lab)
    (hsp : ∀ t, i t ∈ Vg lab → ∃ r : Fin m → A, t = ∑ k, r k • b k) :
    LinearIndependent L (fun k => β (b k)) ∧ Submodule.span L (Set.range fun k => β (b k)) = W lab := by sorry

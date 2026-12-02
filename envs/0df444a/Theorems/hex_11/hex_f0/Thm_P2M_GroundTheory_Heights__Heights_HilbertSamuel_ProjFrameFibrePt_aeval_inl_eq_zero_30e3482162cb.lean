-- Prove2me | Theorems.hex_11.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_inl_eq_zero_30e3482162cb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_inl_eq_zero_30e3482162cb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:13:35.042705+00:00
-- url     : https://prove2.me/theorems/11f02d13-3c24-5ef5-b9fa-25b2bad97567
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval inl eq zero 30e3482162cb: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval inl eq zero 30e34821
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval inl eq zero 30e3482162cb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Fibre Pt aeval inl eq zero 30e3482162cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameFibrePt.lean#L54-L59

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ] {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {x : Ix κ → Ω}
  {e : Fin (D + 1) → Ix κ}
variable (G : GenFibre (inrV (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))) (graphP x e))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_inl_eq_zero_30e3482162cb {f : MRing (GlobalTheory κ)} (hf : f ∈ coordIdeal ℤ x) :
    aeval (fun p : Ix κ => G.x' (aV D p.2)) f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameFibrePt».«aeval_inl_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_inl_eq_zero_30e3482162cb

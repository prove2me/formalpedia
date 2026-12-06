-- Prove2me | Theorems.hex_43.hex_47.Thm_PositivityTheory_Rg_BcB_CG_ReproA_integral_pi_repro
-- name    : PositivityTheory.Rg.BcB.CG.ReproA.integral_pi_repro
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:07.03831+00:00
-- url     : https://prove2.me/theorems/4347ba8d-6992-50d7-9e74-47c7855947f6
-- title:
--   Repro A: integral pi repro
-- statement:
--   The Repro A construction uses the integral pi repro property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L100-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L100-L142

import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_c9.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.ReproA

theorem PositivityTheory.Rg.BcB.CG.ReproA.integral_pi_repro {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (a : ι → G → ℂ) (ha : ∀ i, Continuous (a i))
    (ha' : ∀ i, HasCompactSupport (a i)) (f : (ι → G) → ℂ) (hf : Continuous f) (s : ι → ℂ)
    (h : ∀ i y, ∫ t, a i t * f (y * Pi.mulSingle i t) ∂μ = s i * f y) :
    ∫ y, (∏ i, a i (y i)) * f y ∂(Measure.pi fun _ => μ) = (∏ i, s i) * f 1 := by sorry

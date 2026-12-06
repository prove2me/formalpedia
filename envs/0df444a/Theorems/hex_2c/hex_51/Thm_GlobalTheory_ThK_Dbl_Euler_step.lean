-- Prove2me | Theorems.hex_2c.hex_51.Thm_GlobalTheory_ThK_Dbl_Euler_step
-- name    : GlobalTheory.ThK.Dbl.Euler.step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:47:58.067262+00:00
-- url     : https://prove2.me/theorems/2c5145d2-ae8a-5ec9-9a5c-ed339241e969
-- title:
--   Euler: step
-- statement:
--   The Euler construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/EulerProd.lean#L174-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/EulerProd.lean#L174-L193

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7c.hex_c5.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerA
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {Y : Spc F E n} {v : Pl F}

theorem GlobalTheory.ThK.Dbl.Euler.step (hL : Y.L.IsLattice E) {μ : Measure (UA σ Y.J)} (hμ : μ.IsHaarMeasure) {ν : Measure (locGrp σ Y v)}
    (hν : ν.IsHaarMeasure) (h1 : ν {g | IntAt v g.1} = 1) {f l : UA σ Y.J → ℂ} (hf : Integrable f μ)
    (hl : ∀ u ∈ locGrp σ Y v, ∀ g, OffAt v g → f (u * g) = l u * f g) (hl1 : ∀ u ∈ locGrp σ Y v, IntAt v u → l u = 1)
    {P : Set (Pl F)} (hv : v ∉ P) :
    ∫ g in {g | ∀ u ∈ P, IntAt u g}, f g ∂μ = (∫ u, l u.1 ∂ν) * ∫ g in {g | ∀ u ∈ insert v P, IntAt u g}, f g ∂μ := by sorry

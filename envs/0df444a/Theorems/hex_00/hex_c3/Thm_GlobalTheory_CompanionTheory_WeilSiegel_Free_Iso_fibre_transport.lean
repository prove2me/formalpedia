-- Prove2me | Theorems.hex_00.hex_c3.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Iso_fibre_transport
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.fibre_transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:53:41.189437+00:00
-- url     : https://prove2.me/theorems/00c35278-4f17-5ca6-866d-36da38a0414d
-- title:
--   Iso: fibre transport
-- statement:
--   The Iso construction uses the fibre transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilFreeOfCongruentForm.lean#L18-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilFreeOfCongruentForm.lean#L18-L67

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_76.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentForm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.SW.SWIsom
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso
variable {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X]
  [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.Iso.fibre_transport {μ : Measure V} {ν : Measure X} {f f' : V → Y} {ι : X → Y} {U : Set V}
    {B : Set X} {fib : X → Measure V} (e : V ≃ₜ V) (hf : ∀ x, f' x = f (e x)) (hU : e ⁻¹' U = U)
    {a : ℝ≥0} (hμ : μ.map e = a • μ) (hfib : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily μ f ι U ν B fib) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsFibreFamily μ f' ι U ν B (fun b => a • (fib b).map e.symm) := by sorry

-- Prove2me | solution 1 for GlobalTheory.FrameTorus.sigma_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:03:02.141565+00:00
-- url     : https://prove2.me/submissions/226cdf8f-3835-4b6a-bc69-785834c0aacf

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_44.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreRest
import Definitions.hex_d8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagKey
import Definitions.hex_aa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTorusElementExists
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.FrameTorus
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.FrameTorus
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (e : E) : σ (σ e) = e := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  apply τ.injective
  rw [h.2.2.2 τ, h.2.2.2 τ, star_star]
end GlobalTheory.FrameTorus
